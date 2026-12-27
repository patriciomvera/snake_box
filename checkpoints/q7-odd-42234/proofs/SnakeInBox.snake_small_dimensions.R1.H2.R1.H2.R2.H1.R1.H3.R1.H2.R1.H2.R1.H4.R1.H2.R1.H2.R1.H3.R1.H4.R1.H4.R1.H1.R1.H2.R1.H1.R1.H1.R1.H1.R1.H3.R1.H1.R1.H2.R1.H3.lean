import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 210015244632126) (lf 155655) (lf 155655)) (node (lf 8560081976655523119240) (lf 14630920282) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12175256455500821782594) (lf 1585320401323032608)) (node (node (lf 1433735) (lf 3244315) (lf 1433735) (lf 1433735)) (node (lf 11879702697) (lf 139650460008506) (lf 11879702697) (lf 11879702697)) (lf 14027448525) (lf 61029808365639)) (node (node (lf 7969714099905612644488) (lf 3375461) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 851282596235411612) (lf 123709622509781) (lf 129207851638955)) (node (node (lf 6509830173) (lf 14630469637) (lf 6509830173) (lf 6509830173)) (lf 8412670170696942895236) (lf 139103322218715) (lf 17248936169))) (node (node (node (lf 1089541) (lf 1148553160883421374) (lf 1089541) (lf 1089541)) (node (lf 129205167038635) (lf 1474712) (lf 129205167038635) (lf 129205167038635)) (lf 5436448843) (lf 8302034753247350751392)) (node (node (lf 1812111379) (lf 3391803) (lf 1812111379) (lf 1812111379)) (node (lf 103915996881045) (lf 128657088397396) (lf 103915996881045) (lf 103915996881045)) (lf 6107586627) (lf 8781695141208057757862)) (node (node (lf 120407060603027) (lf 3178861) (lf 120407060603027) (lf 120407060603027)) (lf 8523341855) (lf 136904298930377) (lf 13429788191944442740780)) (node (node (lf 6644129827) (lf 139271) (lf 6644129827) (lf 6644129827)) (lf 127007083520195) (lf 9298167940976811344028) (lf 1153052362329948336))) (node (node (node (lf 1630343) (lf 3227907) (lf 1630343) (lf 1630343)) (node (lf 11879686315) (lf 14228455508) (lf 11879686315) (lf 11879686315)) (lf 15906513101) (lf 15772459235)) (node (node (lf 1220629) (lf 3162443) (lf 1220629) (lf 1220629)) (node (lf 11584834534455803985946) (lf 16644784218) (lf 11584834534455803985946) (lf 11584834534455803985946)) (lf 1531270608053633044) (lf 128108608430249)) (node (node (lf 6241624093) (lf 3391869) (lf 6241624093) (lf 6241624093)) (lf 97322144410151951708749891) (lf 12765561280206010400794) (lf 139104127590573)) (node (node (lf 125905424130211) (lf 14362402902) (lf 125905424130211) (lf 125905424130211)) (lf 12101532530700077023300) (lf 69825364451407) (lf 16712130775))) (node (node (node (lf 1679493) (lf 3260685) (lf 1679493) (lf 1679493)) (node (lf 7449600047) (lf 15302295652) (lf 7449600047) (lf 7449600047)) (lf 14027448523) (lf 13134568224772871192612)) (node (node (lf 5838659603) (lf 3408215) (lf 5838659603) (lf 5838659603)) (node (lf 855786745484361882) (lf 138553901154406) (lf 855786745484361882) (lf 855786745484361882)) (lf 1540282755446358086) (lf 59930565173323)) (node (node (lf 6375596059) (lf 1089553) (lf 6375596059) (lf 6375596059)) (lf 55531042054213) (lf 53332555817037) (lf 16040911055)) (node (node (lf 96218610196643) (lf 17046757502) (lf 96218610196643) (lf 96218610196643)) (lf 128107668906181) (lf 122610245099679) (lf 208915598770236)))) (node (node (node (node (lf 548883) (lf 1720444884026638398) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 15302008932) (lf 1400875) (lf 1400875)) (lf 120410282221763) (lf 123710025179345)) (node (node (lf 1695919) (lf 3178789) (lf 1695919) (lf 1695919)) (node (lf 483379) (lf 123158724870216) (lf 483379) (lf 483379)) (lf 14027432137) (lf 13208337187768711561254)) (node (node (lf 972865490711117960) (lf 3506533) (lf 972865490711117960) (lf 972865490711117960)) (lf 1135011022027194524) (lf 123709622509769) (lf 1062978719843958954)) (node (node (lf 123705863938201) (lf 15301640197) (lf 123705863938201) (lf 123705863938201)) (lf 43435608825923) (lf 121510733455517) (lf 17248936113))) (node (node (node (lf 565253) (lf 17249067257) (lf 565253) (lf 565253)) (node (lf 129205167022243) (lf 14362542166) (lf 129205167022243) (lf 129205167022243)) (lf 5436448837) (lf 9445746396616225063072)) (node (node (lf 3422740499) (lf 3408193) (lf 3422740499) (lf 3422740499)) (node (lf 846776247694688404) (lf 119861129461846) (lf 846776247694688404) (lf 846776247694688404)) (lf 14295916739) (lf 1908841)) (node (node (lf 120409073901723) (lf 3482023) (lf 120409073901723) (lf 120409073901723)) (lf 139650796044462) (lf 9150593986187843240136) (lf 15906726061)) (node (node (lf 12013838499) (lf 1245319) (lf 12013838499) (lf 12013838499)) (lf 118211393151171) (lf 1826911) (lf 811059))) (node (node (node (lf 7379382255801213173892) (lf 3350935) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879686309) (lf 15302197348) (lf 11879686309) (lf 11879686309)) (lf 8707854109071898132676) (lf 15504007363)) (node (node (lf 99516339626131) (lf 3342667) (lf 99516339626131) (lf 99516339626131)) (node (lf 105016045559963) (lf 126458870415456) (lf 105016045559963) (lf 105016045559963)) (lf 121510599237829) (lf 136904835899593)) (node (node (lf 14832345243) (lf 3506557) (lf 14832345243) (lf 14832345243)) (lf 15235326147) (lf 122610379350171) (lf 61030076833871)) (node (node (lf 99517413531813) (lf 15033491552) (lf 99517413531813) (lf 99517413531813)) (lf 12101532530700077006856) (lf 105784551419033653416149022) (lf 1144050661371723990))) (node (node (node (lf 918828892453732484) (lf 3211535) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 16040468655) (lf 16912908412) (lf 16040468655) (lf 16040468655)) (lf 13893198023) (lf 130307497681061)) (node (node (lf 118207768879251) (lf 3359067) (lf 118207768879251) (lf 118207768879251)) (node (lf 8389107771) (lf 139653681234026) (lf 8389107771) (lf 8389107771)) (lf 12617996332616565440534) (lf 13355938164705535475786)) (node (node (lf 10805829783) (lf 1376261) (lf 10805829783) (lf 10805829783)) (lf 112713432342723) (lf 68725718605909) (lf 140203773485287)) (node (node (lf 783718705347707014) (lf 1376401) (lf 783718705347707014) (lf 783718705347707014)) (lf 119311039013001) (lf 140202699579551) (lf 1711436585126035516)))) (node (node (node (node (lf 1597573) (lf 140204310388959) (lf 1597573) (lf 1597573)) (node (lf 58827831861283) (lf 15704662122) (lf 58827831861283) (lf 58827831861283)) (lf 129206509461699) (lf 141302345490593)) (node (node (lf 401425) (lf 3162411) (lf 401425) (lf 401425)) (node (lf 3959840787) (lf 16644636744) (lf 3959840787) (lf 3959840787)) (lf 1728595) (lf 128108608643239)) (node (node (lf 50031738740763) (lf 3457383) (lf 50031738740763) (lf 50031738740763)) (lf 8523341883) (lf 119311441666201) (lf 59930565189709)) (node (node (lf 1008894837687255184) (lf 15704342533) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 56630687899719) (lf 139103322218709) (lf 17248919729))) (node (node (node (lf 1613957) (lf 141304224751841) (lf 1613957) (lf 1613957)) (node (lf 1053944578930204834) (lf 15436284006) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 7315497029) (lf 6778806339)) (node (node (lf 12013707411) (lf 3195205) (lf 12013707411) (lf 12013707411)) (node (lf 4228276247) (lf 128657222615126) (lf 4228276247) (lf 4228276247)) (lf 14430134419) (lf 136904835916005)) (node (node (lf 981886983952629915) (lf 3473779) (lf 981886983952629915) (lf 981886983952629915)) (lf 4228358177) (lf 9150593986187843141784) (lf 139104127639757)) (node (node (lf 15235080355) (lf 1474695) (lf 15235080355) (lf 15235080355)) (lf 7896134315035445444742) (lf 53332690034719) (lf 2023635))) (node (node (node (lf 630801) (lf 3514795) (lf 630801) (lf 630801)) (node (lf 15906218149) (lf 16912810108) (lf 15906218149) (lf 15906218149)) (lf 6376005711) (lf 8634112179769926238370)) (node (node (lf 117108525703317) (lf 3260753) (lf 117108525703317) (lf 117108525703317)) (node (lf 105015911276715) (lf 139653010145376) (lf 105015911276715) (lf 105015911276715)) (lf 990910679573217476) (lf 16712016041)) (node (node (lf 12684861589) (lf 3408255) (lf 12684861589) (lf 12684861589)) (lf 14161633475) (lf 122610245001371) (lf 69826438291535)) (node (node (lf 6641602578041397330052) (lf 15436144742) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 110514274869385) (lf 123710025195679) (lf 141303956185305))) (node (node (node (lf 647175) (lf 3326223) (lf 647175) (lf 647175)) (node (lf 12819226791) (lf 117660227125306) (lf 12819226791) (lf 12819226791)) (lf 16040714439) (lf 130307497435301)) (node (node (lf 963853893275631750) (lf 3277149) (lf 963853893275631750) (lf 963853893275631750)) (lf 8389107741) (lf 122610110881943) (lf 131407546245347)) (node (node (lf 12819095707) (lf 12482723845) (lf 12819095707) (lf 12819095707)) (lf 125907840311491) (lf 53332555767837) (lf 140203773485231)) (node (node (lf 97318121824421) (lf 12483436602) (lf 97318121824421) (lf 97318121824421)) (lf 8560262138234951729288) (lf 9371954918371161129118) (lf 139104127525053)))) (node (node (node (node (lf 1335443) (lf 1153061708850118878) (lf 1335443) (lf 1335443)) (node (lf 102816082665643) (lf 16912621692) (lf 102816082665643) (lf 102816082665643)) (lf 1053955576194228418) (lf 141302345474257)) (node (node (lf 1450129) (lf 3309873) (lf 1450129) (lf 1450129)) (node (lf 12550824099) (lf 119860995244116) (lf 12550824099) (lf 12550824099)) (lf 5704933395) (lf 135805726941351)) (node (node (lf 87421711769747) (lf 3359083) (lf 87421711769747) (lf 87421711769747)) (lf 8523341883) (lf 123709622493337) (lf 68726792429645)) (node (node (lf 3422855203) (lf 16912449541) (lf 3422855203) (lf 3422855203)) (lf 98530627489893313900199942) (lf 139103053717709) (lf 17248690353))) (node (node (node (lf 581639) (lf 3162371) (lf 581639) (lf 581639)) (node (lf 7315234859) (lf 17046896766) (lf 7315234859) (lf 7315234859)) (lf 14832738507) (lf 6913024035)) (node (node (lf 14161207443) (lf 3342663) (lf 14161207443) (lf 14161207443)) (node (lf 33539064422427) (lf 123159932829786) (lf 33539064422427) (lf 33539064422427)) (lf 1744981) (lf 15638257865)) (node (node (lf 2214830101) (lf 3449251) (lf 2214830101) (lf 2214830101)) (lf 4765294659) (lf 50033349713947) (lf 15906676909)) (node (node (lf 1351717) (lf 13422878792) (lf 1351717) (lf 1351717)) (lf 8486466157489704943750) (lf 69825498701903) (lf 1728691))) (node (node (node (lf 1417361) (lf 3227913) (lf 1417361) (lf 1417361)) (node (lf 3154468903) (lf 14228553812) (lf 3154468903) (lf 3154468903)) (lf 7449731147) (lf 59930430971941)) (node (node (lf 7822122132367603810436) (lf 3424597) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 855787295844221098) (lf 138553766936676) (lf 855787295844221098) (lf 855787295844221098)) (lf 990909030104334484) (lf 1925227)) (node (node (lf 1302559) (lf 3539327) (lf 1302559) (lf 1302559)) (lf 55530236715075) (lf 990912328639266970) (lf 17114718443)) (node (node (lf 8412526040113757855876) (lf 2031751) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 128107668906183) (lf 140202833862863) (lf 136905708339416))) (node (node (node (lf 1302673) (lf 3277077) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 126456320278586) (lf 1450033) (lf 1450033)) (lf 53331750412361) (lf 1062975421309026468)) (node (node (lf 119307280507017) (lf 3408225) (lf 119307280507017) (lf 119307280507017)) (lf 139100906021037) (lf 9076798002144061571222) (lf 130307900137643)) (node (node (lf 14966841503) (lf 14227767301) (lf 14966841503) (lf 14966841503)) (lf 125908377215173) (lf 68725718556701) (lf 16040960233)) (node (node (lf 128104984289445) (lf 14228267092) (lf 128104984289445) (lf 128104984289445)) (lf 58829979623499) (lf 1585320401457348688) (lf 139104060407996))))) (node (node (node (node (node (lf 286727) (lf 210015244501054) (lf 286727) (lf 286727)) (node (lf 1044928033423917192) (lf 15033171985) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 12175328513094859710530) (lf 123710025212121)) (node (node (lf 1695879) (lf 3277083) (lf 1695879) (lf 1695879)) (node (lf 11879686313) (lf 116561655005256) (lf 11879686313) (lf 11879686313)) (lf 123709085573321) (lf 56631493189671)) (node (node (lf 972865490711134356) (lf 3391845) (lf 972865490711134356) (lf 972865490711134356)) (lf 1135011022429913260) (lf 119311441764553) (lf 1071986469458690250)) (node (node (lf 88521357631641) (lf 14630821978) (lf 88521357631641) (lf 88521357631641)) (lf 8412670172895966150788) (lf 123709890977949) (lf 16040927441))) (node (node (node (lf 73733) (lf 141304359002361) (lf 73733) (lf 73733)) (node (lf 102816082649251) (lf 12483493946) (lf 102816082649251) (lf 102816082649251)) (lf 5167996997) (lf 9445746397716005191840)) (node (node (lf 3422724115) (lf 3440955) (lf 3422724115) (lf 3422724115)) (node (lf 103366241173668) (lf 16644735060) (lf 103366241173668) (lf 103366241173668)) (lf 6107586579) (lf 9076843046387410583718)) (node (node (lf 120409073885339) (lf 3342701) (lf 120409073885339) (lf 120409073885339)) (lf 140200551866543) (lf 123709622395033) (lf 15906726117)) (node (node (lf 87650737709102135901454371) (lf 1105937) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 118211393167559) (lf 9298167940976811278492) (lf 1153052362061512880))) (node (node (node (lf 1188959098322862084) (lf 3260675) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611234469) (lf 14362673238) (lf 11611234469) (lf 11611234469)) (lf 14832738501) (lf 15369789635)) (node (node (lf 1243008891726479364) (lf 3195211) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 11584834533905444192282) (lf 138553095848026) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 12544200348022960848916) (lf 16712016101)) (node (node (lf 10805813403) (lf 3416479) (lf 10805813403) (lf 10805813403)) (lf 13356277955) (lf 12765570287405265141786) (lf 9298226494919463764140)) (node (node (lf 99517413499043) (lf 14630469639) (lf 99517413499043) (lf 99517413499043)) (lf 99135754491495030974873608) (lf 69825364451359) (lf 17114783975))) (node (node (node (lf 1417373) (lf 3293453) (lf 1417373) (lf 1417373)) (node (lf 11879702699) (lf 15436513382) (lf 11879702699) (lf 11879702699)) (lf 14027448519) (lf 13134568226422339960868)) (node (node (lf 5838725143) (lf 3424599) (lf 5838725143) (lf 5838725143)) (node (lf 1548349) (lf 139653412798566) (lf 1548349) (lf 1548349)) (lf 1540282755446358038) (lf 59930565173291)) (node (node (lf 6375596055) (lf 1187973) (lf 6375596055) (lf 6375596055)) (lf 55531042086981) (lf 68725987057755) (lf 16040911023)) (node (node (lf 127004935774371) (lf 1245201) (lf 127004935774371) (lf 127004935774371)) (lf 119310502109321) (lf 140202699612367) (lf 208915598639164)))) (node (node (node (node (lf 9518817198302440767492) (lf 141304358953183) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 58827831877675) (lf 15435874321) (lf 58827831877675) (lf 58827831877675)) (lf 129206375243971) (lf 141302345490649)) (node (node (lf 927837191354318982) (lf 3195173) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 417827) (lf 125357748158536) (lf 417827) (lf 417827)) (lf 15101206733) (lf 13208364209916567142438)) (node (node (lf 1269787) (lf 3359079) (lf 1269787) (lf 1269787)) (lf 1564735) (lf 136904298930391) (lf 1071985919098699946)) (node (node (lf 725166411895472272) (lf 15301910628) (lf 725166411895472272) (lf 725166411895472272)) (lf 47833655337027) (lf 139103053766861) (lf 17248919785))) (node (node (node (lf 1122437) (lf 141304358969569) (lf 1122437) (lf 1122437)) (node (lf 837765199746654370) (lf 14630977626) (lf 837765199746654370) (lf 837765199746654370)) (lf 6241787981) (lf 1859683)) (node (node (lf 3422773267) (lf 3522881) (lf 3422773267) (lf 3422773267)) (node (lf 103366241058964) (lf 123159664394326) (lf 103366241058964) (lf 103366241058964)) (lf 14295916691) (lf 57731273498697)) (node (node (lf 120409073868947) (lf 3359091) (lf 120409073868947) (lf 120409073868947)) (lf 139650796044446) (lf 8265118743802991411352) (lf 139104127639781)) (node (node (lf 15235063971) (lf 1376263) (lf 15235063971) (lf 15235063971)) (lf 127007486173379) (lf 53332690034775) (lf 679987))) (node (node (node (lf 7379454313395251101828) (lf 3416479) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 12685025453) (lf 15436415078) (lf 12685025453) (lf 12685025453)) (lf 1695823) (lf 15504007331)) (node (node (lf 117108525670547) (lf 3178833) (lf 117108525670547) (lf 117108525670547)) (node (lf 103916399648939) (lf 128657893703776) (lf 103916399648939) (lf 103916399648939)) (lf 121510599237781) (lf 136904835899561)) (node (node (lf 10805813397) (lf 3539325) (lf 10805813397) (lf 10805813397)) (lf 13624729795) (lf 121510733439179) (lf 61030076833839)) (node (node (lf 125905692598437) (lf 15301640199) (lf 125905692598437) (lf 125905692598437)) (lf 114912455614661) (lf 123710025195735) (lf 141303956300009))) (node (node (node (lf 253969) (lf 3244303) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 17047126142) (lf 11745452199) (lf 11745452199)) (lf 14966972619) (lf 125909316706469)) (node (node (lf 118208171548823) (lf 3391835) (lf 118208171548823) (lf 118208171548823)) (node (lf 68723570860077) (lf 16913465468) (lf 68723570860077) (lf 68723570860077)) (lf 119311441748167) (lf 13355938164705535475754)) (node (node (lf 12819112095) (lf 1376389) (lf 12819112095) (lf 12819112095)) (lf 117111478853827) (lf 68725718605901) (lf 131407411994831)) (node (node (lf 1035920284480454790) (lf 1474577) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8560262142083443769540) (lf 9371954918371161194702) (lf 141304224653533)))) (node (node (node (node (lf 1204359) (lf 140204310388927) (lf 1204359) (lf 1204359)) (node (lf 10994520702001000833058) (lf 2031633) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 129207314800843) (lf 123709890961617)) (node (node (lf 663569) (lf 3244331) (lf 663569) (lf 663569)) (node (lf 12550840499) (lf 138551887888456) (lf 12550840499) (lf 12550840499)) (lf 5839167571) (lf 135805726957799)) (node (node (lf 50031738707987) (lf 3506535) (lf 50031738707987) (lf 50031738707987)) (lf 1040447) (lf 136903762043033) (lf 59930565189677)) (node (node (lf 1335331) (lf 15704563818) (lf 1335331) (lf 1335331)) (lf 47834057990211) (lf 123709890928797) (lf 17248886993))) (node (node (node (lf 73735) (lf 17249050849) (lf 73735) (lf 73735)) (node (lf 1053944579064422562) (lf 15704719466) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 7315628109) (lf 6778806307)) (node (node (lf 14161191059) (lf 3227973) (lf 14161191059) (lf 14161191059)) (node (lf 4228177943) (lf 16644751446) (lf 4228177943) (lf 4228177943)) (lf 14698569923) (lf 128108608659657)) (node (node (lf 1286173) (lf 3506547) (lf 1286173) (lf 1286173)) (lf 499745) (lf 9150593986187708924056) (lf 139104127639725)) (node (node (lf 12013887651) (lf 12482723847) (lf 12013887651) (lf 12013887651)) (lf 8486430125394151096454) (lf 53332690001999) (lf 2023603))) (node (node (node (lf 630813) (lf 3547567) (lf 630813) (lf 630813)) (node (lf 15906349229) (lf 17047027838) (lf 15906349229) (lf 15906349229)) (lf 7449747535) (lf 1876069)) (node (node (lf 117110136316053) (lf 3342673) (lf 117110136316053) (lf 117110136316053)) (node (lf 105015911276699) (lf 126459138850916) (lf 105015911276699) (lf 105015911276699)) (lf 8117540287063797563540) (lf 15638012073)) (node (node (lf 14832345237) (lf 3441023) (lf 14832345237) (lf 14832345237)) (lf 15235375299) (lf 999920078253867210) (lf 69826438291503)) (node (node (lf 8412490009117514285188) (lf 15704342535) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 119311039013063) (lf 123710025162959) (lf 1153058410315186392))) (node (node (node (lf 385055) (lf 3178773) (lf 385055) (lf 385055)) (node (lf 16040452263) (lf 119859250413626) (lf 16040452263) (lf 16040452263)) (lf 16040845519) (lf 1062977070778040516)) (node (node (lf 963857191877664902) (lf 3318163) (lf 963857191877664902) (lf 963857191877664902)) (lf 103916399665325) (lf 122609976533143) (lf 131407546245323)) (node (node (lf 14966579355) (lf 12483338298) (lf 14966579355) (lf 14966579355)) (lf 125908377182403) (lf 68725987057741) (lf 140203773452495)) (node (node (lf 128104447402149) (lf 13422362641) (lf 128104447402149) (lf 128104447402149)) (lf 8560262142083443769480) (lf 9371954918370892693662) (lf 140754468831452)))) (node (node (node (node (lf 1597587) (lf 1153061708850118846) (lf 1597587) (lf 1597587)) (node (lf 129204361732267) (lf 17046683665) (lf 129204361732267) (lf 129204361732267)) (lf 1053962173398221003) (lf 141302345474209)) (node (node (lf 1712273) (lf 3424567) (lf 1712273) (lf 1712273)) (node (lf 12550824083) (lf 123159530176596) (lf 12550824083) (lf 12550824083)) (lf 6107619411) (lf 131407143297191)) (node (node (lf 102815008792731) (lf 3391851) (lf 102815008792731) (lf 102815008792731)) (lf 69823216705583) (lf 136903762026697) (lf 68726792429613)) (node (node (lf 2886000675) (lf 16912523388) (lf 2886000675) (lf 2886000675)) (lf 98531217785703672605851654) (lf 139103053717661) (lf 1153052362330144976))) (node (node (node (lf 1122439) (lf 3187075) (lf 1122439) (lf 1122439)) (node (lf 4094009381) (lf 1474728) (lf 4094009381) (lf 4094009381)) (lf 15906480331) (lf 7181459523)) (node (node (lf 12013756563) (lf 3408201) (lf 12013756563) (lf 12013756563)) (node (lf 32439015923739) (lf 125358956118106) (lf 32439015923739) (lf 32439015923739)) (lf 51132995625029) (lf 15638257833)) (node (node (lf 4093911069) (lf 3187075) (lf 4093911069) (lf 4093911069)) (lf 5033730115) (lf 12765570287955625001034) (lf 16980484301)) (node (node (lf 1315075282931302404) (lf 14227767303) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 1646665) (lf 69825498701855) (lf 135255098540210))) (node (node (node (lf 1679505) (lf 3178765) (lf 1679505) (lf 1679505)) (node (lf 7449468971) (lf 14362771542) (lf 7449468971) (lf 7449468971)) (lf 6375989319) (lf 13134568226422340206660)) (node (node (lf 7822230220957683957892) (lf 3473749) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 855787295844221082) (lf 139653278580836) (lf 855787295844221082) (lf 855787295844221082)) (lf 990910679573102740) (lf 61030211084387)) (node (node (lf 2214846491) (lf 57349) (lf 2214846491) (lf 2214846491)) (lf 55531042021443) (lf 999919527894007962) (lf 16040943823)) (node (node (lf 1368103) (lf 16912449543) (lf 1368103) (lf 1368103)) (lf 119311039013061) (lf 140202833862815) (lf 140754200363224))) (node (node (node (lf 1433745) (lf 3227927) (lf 1433745) (lf 1433745)) (node (lf 1369121227842879504) (lf 128655343566906) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 53331750395977) (lf 1062977070777794724)) (node (node (lf 119307817394325) (lf 3440993) (lf 119307817394325) (lf 119307817394325)) (lf 139100906021021) (lf 9076770979996205891734) (lf 131407411962059)) (node (node (lf 8191210140627843104918) (lf 14228168788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 125908377247941) (lf 105180088500219139439820828) (lf 17248936173)) (node (node (lf 128104447385737) (lf 14362001425) (lf 128104447385737) (lf 128104447385737)) (lf 58829174300739) (lf 1585320401457348640) (lf 2089087))))) (node (node (node (node (node (lf 548871) (lf 1720444884026638398) (lf 548871) (lf 548871)) (node (lf 1044931881915957384) (lf 15033573472) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 120410416455883) (lf 123710025212113)) (node (node (lf 1433759) (lf 3424547) (lf 1433759) (lf 1433759)) (node (lf 797232803100295312) (lf 117661166649416) (lf 797232803100295312) (lf 797232803100295312)) (lf 14027448521) (lf 13208364209916567371846)) (node (node (lf 972861642219094152) (lf 3424613) (lf 972861642219094152) (lf 972861642219094152)) (lf 1135011022429913244) (lf 136903762043093) (lf 1071986469458690218)) (node (node (lf 123705863954589) (lf 15033171973) (lf 123705863954589) (lf 123705863954589)) (lf 8412670172896167501956) (lf 121510733455565) (lf 16040927409))) (node (node (node (lf 172037) (lf 17249067261) (lf 172037) (lf 172037)) (node (lf 129204361715875) (lf 13423018056) (lf 129204361715875) (lf 129204361715875)) (lf 6241755211) (lf 9445746397716005126304)) (node (node (lf 5570207763) (lf 3522875) (lf 5570207763) (lf 5570207763)) (node (lf 103366241173652) (lf 138552693194836) (lf 103366241173652) (lf 103366241173652)) (lf 14430150867) (lf 9076870068535266164902)) (node (node (lf 102815008776339) (lf 3285391) (lf 102815008776339) (lf 102815008776339)) (lf 140200551866527) (lf 136904298930329) (lf 16980484331)) (node (node (lf 11208532131) (lf 1187975) (lf 11208532131) (lf 11208532131)) (lf 127007486189767) (lf 9298154428528259072156) (lf 1153051262549885104))) (node (node (node (lf 110512261243017) (lf 3293443) (lf 110512261243017) (lf 110512261243017)) (node (lf 12684992683) (lf 14631108698) (lf 12684992683) (lf 12684992683)) (lf 15906480325) (lf 15369789603)) (node (node (lf 99516071190675) (lf 3244363) (lf 99516071190675) (lf 99516071190675)) (node (lf 105016045559987) (lf 139652607492186) (lf 105016045559987) (lf 105016045559987)) (lf 1531274456545656852) (lf 15638241481)) (node (node (lf 10537361557) (lf 3441021) (lf 10537361557) (lf 10537361557)) (lf 13624713411) (lf 122610379350227) (lf 1957999)) (node (node (lf 125905692565667) (lf 14630838362) (lf 125905692565667) (lf 125905692565667)) (lf 12101532526851584983048) (lf 69825364418639) (lf 17114783959))) (node (node (node (lf 1679517) (lf 3326221) (lf 1679517) (lf 1679517)) (node (lf 11879702695) (lf 15704948842) (lf 11879702695) (lf 11879702695)) (lf 14966989007) (lf 128108474425541)) (node (node (lf 10256777031044682629126) (lf 3473751) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 4094124077) (lf 16644915306) (lf 4094124077) (lf 4094124077)) (lf 1540278906820018198) (lf 59930564976683)) (node (node (lf 6375858207) (lf 1245189) (lf 6375858207) (lf 6375858207)) (lf 97926090784102505085681668) (lf 53332555816989) (lf 17114718415)) (node (node (lf 127005338443943) (lf 1245329) (lf 127005338443943) (lf 127005338443943)) (lf 128106595131529) (lf 140202699612319) (lf 1711436585126035516)))) (node (node (node (node (lf 1204357) (lf 141304358953151) (lf 1204357) (lf 1204357)) (node (lf 58827026554915) (lf 15436226662) (lf 58827026554915) (lf 58827026554915)) (lf 129207314784459) (lf 141302345490641)) (node (node (lf 139273) (lf 3227941) (lf 139273) (lf 139273)) (node (lf 417811) (lf 126457259802696) (lf 417811) (lf 417811)) (lf 15101206729) (lf 13208364209366475784230)) (node (node (lf 32437673631771) (lf 3408231) (lf 32437673631771) (lf 32437673631771)) (lf 516155) (lf 123709622509721) (lf 1941613)) (node (node (lf 1008894837821505680) (lf 15435874309) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 56629748359235) (lf 139103053766813) (lf 15906709713))) (node (node (node (lf 1220741) (lf 17249067233) (lf 1220741) (lf 1220741)) (node (lf 1053937981860438178) (lf 15033630816) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 7315529805) (lf 6913040483)) (node (node (lf 10134659219) (lf 3547567) (lf 10134659219) (lf 10134659219)) (node (lf 417815) (lf 125358687682646) (lf 417815) (lf 417815)) (lf 14698602707) (lf 197919140249672)) (node (node (lf 837756402579759250) (lf 3391859) (lf 837756402579759250) (lf 837756402579759250)) (lf 1144019321196232862) (lf 9150593986187843240088) (lf 130307900350669)) (node (node (lf 11476983971) (lf 1376391) (lf 11476983971) (lf 11476983971)) (lf 127008023044291) (lf 53332690034767) (lf 203416228479026))) (node (node (node (lf 237585) (lf 3449251) (lf 237585) (lf 237585)) (node (lf 15906250925) (lf 15704850538) (lf 15906250925) (lf 15906250925)) (lf 5436465227) (lf 15772442819)) (node (node (lf 117110136283283) (lf 3211601) (lf 117110136283283) (lf 117110136283283)) (node (lf 103916399648923) (lf 16644833376) (lf 103916399648923) (lf 103916399648923)) (lf 119311307415701) (lf 128108474212521)) (node (node (lf 12684894365) (lf 3359103) (lf 12684894365) (lf 12684894365)) (lf 14161600707) (lf 121510733373595) (lf 69826438324303)) (node (node (lf 125906229469349) (lf 15301927012) (lf 125906229469349) (lf 125906229469349)) (lf 119310502125765) (lf 123710025195727) (lf 141303956299993))) (node (node (node (lf 385041) (lf 3260687) (lf 385041) (lf 385041)) (node (lf 12819226795) (lf 109963645616186) (lf 12819226795) (lf 12819226795)) (lf 16040714443) (lf 130307766132933)) (node (node (lf 118208171532435) (lf 3440987) (lf 118208171532435) (lf 118208171532435)) (node (lf 68723570860061) (lf 17047683198) (lf 68723570860061) (lf 68723570860061)) (lf 122610110881991) (lf 13355929156955920744490)) (node (node (lf 14966595743) (lf 1474565) (lf 14966595743) (lf 14966595743)) (lf 125907571876035) (lf 53332555767885) (lf 131407411994799)) (node (node (lf 1035923583082487942) (lf 1474705) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 7969930299079227113608) (lf 8265145767599913156766) (lf 141304224653501)))) (node (node (node (node (lf 1335431) (lf 140204310257855) (lf 1335431) (lf 1335431)) (node (lf 10994736874783114616866) (lf 2031761) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 129207314768067) (lf 141302345474265)) (node (node (lf 1187977) (lf 3309867) (lf 1187977) (lf 1187977)) (node (lf 12148170915) (lf 139651399532616) (lf 12148170915) (lf 12148170915)) (lf 6107603027) (lf 128108608413863)) (node (node (lf 10404224882845128286226) (lf 3539303) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 8523341871) (lf 123709622493385) (lf 68726792478797)) (node (node (lf 2617548835) (lf 2031621) (lf 2617548835) (lf 2617548835)) (lf 56630687883331) (lf 139103322218701) (lf 17248886961))) (node (node (node (lf 188423) (lf 17249018081) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 2031768) (lf 1417261) (lf 1417261)) (lf 14027432139) (lf 7181492323)) (node (node (lf 10403111059) (lf 3342661) (lf 10403111059) (lf 10403111059)) (node (lf 1396149972701069334) (lf 138552827412566) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 14698569875) (lf 128108608659625)) (node (node (lf 1946378261) (lf 3539315) (lf 1946378261) (lf 1946378261)) (lf 1441185969645944864) (lf 1794139) (lf 16980484325)) (node (node (lf 15235113123) (lf 12483354682) (lf 15235113123) (lf 15235113123)) (lf 8486466154191170060422) (lf 69825498701911) (lf 1859795))) (node (node (node (lf 9887797121271134814212) (lf 3383707) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 8707709976289488486564) (lf 12483723322) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 5302214727) (lf 59930162520133)) (node (node (lf 117110136348821) (lf 3375445) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015911211163) (lf 128658162139236) (lf 105015911211163) (lf 105015911211163)) (lf 990910679573217428) (lf 136904835670185)) (node (node (lf 14832607389) (lf 3473791) (lf 14832607389) (lf 14832607389)) (lf 8338874188302428700867) (lf 999920078253867162) (lf 13503516619794991923246)) (node (node (lf 8412526037914533249156) (lf 15704580202) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 128107132035271) (lf 140202833862871) (lf 140754200477928))) (node (node (node (lf 647199) (lf 3195157) (lf 647199) (lf 647199)) (node (lf 16040583343) (lf 123157785346106) (lf 16040583343) (lf 16040583343)) (lf 8781650092566125297862) (lf 1062977070778040484)) (node (node (lf 963857191810515078) (lf 3342687) (lf 963857191810515078) (lf 963857191810515078)) (lf 103916399665309) (lf 9076798002144061571270) (lf 131407546245291)) (node (node (lf 12819095703) (lf 13422362629) (lf 12819095703) (lf 12819095703)) (lf 117111747322053) (lf 68725987057693) (lf 140203773452463)) (node (node (lf 97318121824393) (lf 13422960712) (lf 97318121824393) (lf 97318121824393)) (lf 8560262142083443753096) (lf 9371950412022486253726) (lf 140754468831420)))) (node (node (node (node (lf 1597603) (lf 1153061708849987774) (lf 1597603) (lf 1597603)) (node (lf 102815948431523) (lf 17046839422) (lf 102815948431523) (lf 102815948431523)) (lf 1053962173398212802) (lf 123709622460577)) (node (node (lf 1204243) (lf 3522871) (lf 1204243) (lf 1204243)) (node (lf 837768498751226002) (lf 125358553464916) (lf 837768498751226002) (lf 837768498751226002)) (lf 5839151171) (lf 9076870068535266394310)) (node (node (lf 120407194837147) (lf 3457387) (lf 120407194837147) (lf 120407194837147)) (lf 69823216705567) (lf 119311307448473) (lf 13429720636300764741676)) (node (node (lf 3422871587) (lf 17046683653) (lf 3422871587) (lf 3422871587)) (lf 113812943986883) (lf 9298167940976811344076) (lf 1153052362330144944))) (node (node (node (lf 1237127) (lf 3195139) (lf 1237127) (lf 1237127)) (node (lf 7315234853) (lf 12483625018) (lf 7315234853) (lf 7315234853)) (lf 14027432133) (lf 7181459491)) (node (node (lf 14161240211) (lf 3457353) (lf 14161240211) (lf 14161240211)) (node (lf 11584834534455804051498) (lf 126458467762266) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 1531274456545771588) (lf 136904835915977)) (node (node (lf 4093878293) (lf 3219847) (lf 4093878293) (lf 4093878293)) (lf 5033746499) (lf 12765570287955625000986) (lf 16980484269)) (node (node (lf 95119098552483) (lf 14228185172) (lf 95119098552483) (lf 95119098552483)) (lf 44535120453701) (lf 52232909938767) (lf 17114800375))) (node (node (node (lf 1286277) (lf 3195149) (lf 1286277) (lf 1286277)) (node (lf 4228243495) (lf 14631207002) (lf 4228243495) (lf 4228243495)) (lf 7449731143) (lf 13134568226422340206628)) (node (node (lf 7822230220957885309060) (lf 3490133) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 855787295844155546) (lf 128658296356966) (lf 855787295844155546) (lf 855787295844155546)) (lf 1761367) (lf 61030211084363)) (node (node (lf 2080595991) (lf 1105925) (lf 2080595991) (lf 2080595991)) (lf 46734412161093) (lf 1810525) (lf 16040943791)) (node (node (lf 6912532515) (lf 16912539772) (lf 6912532515) (lf 6912532515)) (lf 128107132035269) (lf 122610245099727) (lf 2072701))) (node (node (node (lf 1695889) (lf 3162395) (lf 1695889) (lf 1695889)) (node (lf 97318524526761) (lf 16644522042) (lf 97318524526761) (lf 97318524526761)) (lf 12396576851988690042896) (lf 1892455)) (node (node (lf 119307280490633) (lf 3490145) (lf 119307280490633) (lf 119307280490633)) (lf 139100905971885) (lf 9076798002144061472918) (lf 131407411962027)) (node (node (lf 1318945) (lf 14362001413) (lf 1318945) (lf 1318945)) (lf 7822338331541218279556) (lf 123709890978005) (lf 16040960209)) (node (node (lf 792726454291169416) (lf 14362484822) (lf 792726454291169416) (lf 792726454291169416)) (lf 58829979639883) (lf 12986944728738600452128) (lf 69826438225983))))) (node (node (node (node (node (lf 286739) (lf 1720444884026638398) (lf 286739) (lf 286739)) (node (lf 1044931881915941000) (lf 15301640209) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 129206509478091) (lf 141302345490653)) (node (node (lf 1695903) (lf 3522851) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 119860189937736) (lf 1466419) (lf 1466419)) (lf 15101206735) (lf 13208364209916567371814)) (node (node (lf 972865490711134344) (lf 3457381) (lf 972865490711134344) (lf 972865490711134344)) (lf 1135011022429847708) (lf 119311441764505) (lf 1071986469458493610)) (node (node (lf 123705863954585) (lf 15033475168) (lf 123705863954585) (lf 123705863954585)) (lf 1630279) (lf 139103053766869) (lf 17248936145))) (node (node (node (lf 303109) (lf 141304359002337) (lf 303109) (lf 303109)) (node (lf 129205167055019) (lf 14228324436) (lf 129205167055019) (lf 129205167055019)) (lf 7315497035) (lf 9445746397715736690848)) (node (node (lf 1812127763) (lf 3350935) (lf 1812127763) (lf 1812127763)) (node (lf 99517749035156) (lf 139652204838996) (lf 99517749035156) (lf 99517749035156)) (lf 14698586323) (lf 9076870067985174806694)) (node (node (lf 120407194820755) (lf 3309935) (lf 120407194820755) (lf 120407194820755)) (lf 105015844126878) (lf 136903761928345) (lf 15906726093)) (node (node (lf 11476967587) (lf 1245191) (lf 11476967587) (lf 11476967587)) (lf 127008023060679) (lf 9298167940976408625308) (lf 811091))) (node (node (node (lf 6198790635083801870468) (lf 3326211) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 15906218155) (lf 15033761888) (lf 15906218155) (lf 15906218155)) (lf 15906611405) (lf 15772475619)) (node (node (lf 117108257235091) (lf 3260747) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559979) (lf 125359358771296) (lf 105016045559979) (lf 105016045559979)) (lf 119311307530389) (lf 15638241449)) (node (node (lf 12684861595) (lf 3473789) (lf 12684861595) (lf 12684861595)) (lf 14161584323) (lf 122610379350219) (lf 69826438324327)) (node (node (lf 125906229436579) (lf 15033171975) (lf 125906229436579) (lf 125906229436579)) (lf 12101532530700077023240) (lf 69825364418591) (lf 16577781975))) (node (node (node (lf 1679533) (lf 3162383) (lf 1679533) (lf 1679533)) (node (lf 12819243183) (lf 2031796) (lf 12819243183) (lf 12819243183)) (lf 16040730831) (lf 130307497681093)) (node (node (lf 87421443301523) (lf 3490135) (lf 87421443301523) (lf 87421443301523)) (node (lf 4094124061) (lf 138554169589866) (lf 4094124061) (lf 4094124061)) (lf 1540282755446259734) (lf 61030076801067)) (node (node (lf 10805829787) (lf 1245317) (lf 10805829787) (lf 10805829787)) (lf 97926681079912863791333380) (lf 51133398294605) (lf 17114718383)) (node (node (lf 127005338427555) (lf 1376273) (lf 127005338427555) (lf 127005338427555)) (lf 128107668971721) (lf 140202699579599) (lf 1711436585126035516)))) (node (node (node (node (lf 1335429) (lf 141304358756543) (lf 1335429) (lf 1335429)) (node (lf 58827831894059) (lf 15704342545) (lf 58827831894059) (lf 58827831894059)) (lf 120410416439491) (lf 123710025113761)) (node (node (lf 270353) (lf 3309861) (lf 270353) (lf 270353)) (node (lf 3959840803) (lf 128656283091016) (lf 3959840803) (lf 3959840803)) (lf 8265082710607389065360) (lf 128108608643271)) (node (node (lf 50031738724379) (lf 3424615) (lf 50031738724379) (lf 50031738724379)) (lf 4228341807) (lf 136903762043081) (lf 68726792478821)) (node (node (lf 1008894837821472912) (lf 15436128358) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 56630151028807) (lf 123709890928845) (lf 17248919761))) (node (node (node (lf 1351813) (lf 17249050873) (lf 1351813) (lf 1351813)) (node (lf 1053944579064430763) (lf 15302066276) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 6241755205) (lf 7181475939)) (node (node (lf 10403094675) (lf 3424579) (lf 10403094675) (lf 10403094675)) (node (lf 319511) (lf 126458199326806) (lf 319511) (lf 319511)) (lf 14430134467) (lf 15638257893)) (node (node (lf 981871590655615122) (lf 3424627) (lf 981871590655615122) (lf 981871590655615122)) (lf 139650795946142) (lf 9150562459341049888920) (lf 130307900350637)) (node (node (lf 12013854883) (lf 1474567) (lf 12013854883) (lf 12013854883)) (lf 127008023109831) (lf 69825498701915) (lf 2023651))) (node (node (node (lf 368657) (lf 3482023) (lf 368657) (lf 368657)) (node (lf 12684992677) (lf 2031784) (lf 12684992677) (lf 12684992677)) (lf 5436465223) (lf 15772442787)) (node (node (lf 99516339658901) (lf 3244369) (lf 99516339658901) (lf 99516339658901)) (node (lf 103916399583387) (lf 138553498501216) (lf 103916399583387) (lf 103916399583387)) (lf 121510330671253) (lf 16712016073)) (node (node (lf 14832378013) (lf 3383707) (lf 14832378013) (lf 14832378013)) (lf 15235342531) (lf 122610245066907) (lf 69826438324271)) (node (node (lf 125906229502117) (lf 15435874311) (lf 125906229502117) (lf 125906229502117)) (lf 128106595147973) (lf 140202833862875) (lf 136905775456473))) (node (node (node (lf 647185) (lf 3293455) (lf 647185) (lf 647185)) (node (lf 16040452267) (lf 116560715481146) (lf 16040452267) (lf 16040452267)) (lf 14966972615) (lf 128108474179749)) (node (node (lf 711652314142883974) (lf 3490139) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8389107757) (lf 139654889193596) (lf 8389107757) (lf 8389107757)) (lf 135804653084887) (lf 13355938164155175485482)) (node (node (lf 10671579287) (lf 1474693) (lf 10671579287) (lf 10671579287)) (lf 117111747289283) (lf 68725987057749) (lf 140203773485263)) (node (node (lf 1035923583015338118) (lf 12482723857) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 8560226109437932765320) (lf 9371954918371161194654) (lf 141304224522429)))) (node (node (node (node (lf 1597575) (lf 140203773386943) (lf 1597575) (lf 1597575)) (node (lf 10994736881380318609451) (lf 16912449553) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 981897982156300482) (lf 123709890961569)) (node (node (lf 1319057) (lf 3178801) (lf 1319057) (lf 1319057)) (node (lf 12148170899) (lf 117661971955796) (lf 12148170899) (lf 12148170899)) (lf 5704933443) (lf 131407143526567)) (node (node (lf 10404368998033204142098) (lf 3211625) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 8523341855) (lf 136904298930389) (lf 68726792478765)) (node (node (lf 2885984291) (lf 2031749) (lf 2885984291) (lf 2885984291)) (lf 56630687948871) (lf 139103322218653) (lf 15638077617))) (node (node (node (lf 319495) (lf 1157564759124410592) (lf 319495) (lf 319495)) (node (lf 3020251173) (lf 16912679036) (lf 3020251173) (lf 3020251173)) (lf 13758980293) (lf 6913024067)) (node (node (lf 12013723795) (lf 3211591) (lf 12013723795) (lf 12013723795)) (node (lf 1531963) (lf 139652339056726) (lf 1531963) (lf 1531963)) (lf 8043744303020015894674) (lf 16712016103)) (node (node (lf 4093878299) (lf 3252619) (lf 4093878299) (lf 4093878299)) (lf 1597507) (lf 51133398212635) (lf 15906676941)) (node (node (lf 8338730055520019054755) (lf 13422362631) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8486466157489772093574) (lf 53332690001951) (lf 1859763))) (node (node (node (lf 1286289) (lf 3211529) (lf 1286289) (lf 1286289)) (node (lf 1433647) (lf 13423247432) (lf 1433647) (lf 1433647)) (lf 6375989323) (lf 59930430971973)) (node (node (lf 6641530511650192507012) (lf 3391829) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 102816351084699) (lf 16644866148) (lf 102816351084699) (lf 102816351084699)) (lf 972894631594852500) (lf 9150634525732254580904)) (node (node (lf 8117414157133615939732) (lf 3506559) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1613893) (lf 999920078253801626) (lf 16040943847)) (node (node (lf 8412526040113556504708) (lf 2031623) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 114912455614601) (lf 123710025162911) (lf 140754200477912))) (node (node (node (lf 9961593105864873607174) (lf 3227925) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8781505959783715651750) (lf 125356808634426) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1712209) (lf 1044961022799544484)) (node (node (lf 119307817394327) (lf 3375457) (lf 119307817394327) (lf 119307817394327)) (lf 139100906021045) (lf 8191327264458147414166) (lf 130307900334251)) (node (node (lf 14966579351) (lf 13422862408) (lf 14966579351) (lf 14966579351)) (lf 125907840344261) (lf 68725718556749) (lf 9372022478413690945710)) (node (node (lf 97318121808009) (lf 14227767313) (lf 97318121808009) (lf 97318121808009)) (lf 1663051) (lf 1843297) (lf 140754468700348)))) (node (node (node (node (lf 873787397950718084) (lf 1153061708313116862) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 129204227498147) (lf 1376408) (lf 129204227498147) (lf 129204227498147)) (lf 1679437) (lf 9445746397716005191888)) (node (node (lf 1543675923) (lf 3359035) (lf 1543675923) (lf 1543675923)) (node (lf 103915996995749) (lf 126458065109076) (lf 103915996995749) (lf 103915996995749)) (lf 5839151123) (lf 9076870068535266394278)) (node (node (lf 102814874558611) (lf 3539307) (lf 102814874558611) (lf 102814874558611)) (lf 8523341871) (lf 136903762026649) (lf 13429788191944845393964)) (node (node (lf 3422904355) (lf 17046741118) (lf 3422904355) (lf 3422904355)) (lf 118210990497987) (lf 8265136760400524181660) (lf 1071986469257216176))) (node (node (node (lf 1368199) (lf 3219847) (lf 1368199) (lf 1368199)) (node (lf 7315365933) (lf 13423149128) (lf 7315365933) (lf 7315365933)) (lf 14832771277) (lf 15504023779)) (node (node (lf 7748434236364146507923) (lf 3490121) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11584834534455804051482) (lf 128657491050586) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 1531274456545771540) (lf 136904835915945)) (node (node (lf 6241361941) (lf 3375485) (lf 6241361941) (lf 6241361941)) (lf 6644392003) (lf 12765570287955624935450) (lf 139104127590605)) (node (node (lf 99517145063587) (lf 14362001415) (lf 99517145063587) (lf 99517145063587)) (lf 57729796874311) (lf 69825364451415) (lf 16712130791))) (node (node (node (lf 1417349) (lf 3244301) (lf 1417349) (lf 1417349)) (node (lf 7449468967) (lf 15033860192) (lf 7449468967) (lf 7449468967)) (lf 7449862223) (lf 13134550210374361710628)) (node (node (lf 1237015) (lf 3359063) (lf 1237015) (lf 1237015)) (node (lf 846779546229620890) (lf 16644882534) (lf 846779546229620890) (lf 846779546229620890)) (lf 47834326425623) (lf 61030211084331)) (node (node (lf 4228112411) (lf 1187845) (lf 4228112411) (lf 4228112411)) (lf 55530505183301) (lf 53332555817045) (lf 17114718439)) (node (node (lf 6912598055) (lf 17046683655) (lf 6912598055) (lf 6912598055)) (lf 114912455598217) (lf 140202699612375) (lf 208915598770268))) (node (node (node (lf 1302663) (lf 3195163) (lf 1302663) (lf 1302663)) (node (lf 11879702701) (lf 138550948364346) (lf 11879702701) (lf 11879702701)) (lf 12396644407632502292496) (lf 61029942616135)) (node (node (lf 720660063086346376) (lf 3514795) (lf 720660063086346376) (lf 720660063086346376)) (lf 139100905971869) (lf 9076798001593970114710) (lf 131407411765419)) (node (node (lf 6509830175) (lf 14362386518) (lf 6509830175) (lf 6509830175)) (lf 8412634141899923931268) (lf 123709890977997) (lf 16040960177)) (node (node (lf 1044931881915957412) (lf 14630469649) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 58829979607107) (lf 1585320401457250336) (lf 210015244632158))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x14f429d810f02260ffc1fc8b14918324ec4604305868a10dc1c14303860a018c1814c9f894e155264ec7f70fea166c5894c9b8c5a18bc56f875715c932663f18c97927e21544a68b0a9857122c6154c95888210f43394c938ec6079c34f4c9196b6105a633c3af18cd323e22380690b2e1d0a646c44306f9322e3e3801d075a1a74351876303d1322628785211555321e2218382990b1d8c3d14c83807a010427f89c0990318fc33b4c7f956e14145534c7d949631ee3558a3e964f16345934c798a46189a63bc3a50d3931d63da84d698e712343144bd58a0e2f52638c6b90d3d31be24683f298db1e94635c2690f3531a60f08202917b24a445e4c678ec21a72632c70d0ce5318e35d869e987f16ac2fd4c238632307a4c8c9910e1e26225cec24f00d12376189880090a3237433088511211257e4ca8b9d184625b43de899d0f82257c4be4c2392ca308c3eb851f0a2625e461f897c984725943ea87c10f7e1ef43ed897d131a267428f85270a4a308c4bc8975130a235424983910b6a215446f84e098c31f7c5facbaf127d2e764ca896d17ea1f043e58b9c97eb26544b68bf512ca1f642898b9d973a25f2611c51f1845317e3ac8b6298bb25143ef4c5b8d9e1f6262cc5b518af0c4c4014c558b6a307c629cb9909c1314649c88e298432ce42704b87929e237a4afc96518420c4c5c389850a4a1f5c4af8979187f2fac46d884f120e2e9a5c3cc1f170e25343eb885512be30fa610c7d50fb61ef44ce8313170d2e765ce896506262e1c3ec895f12f22fac46a8855129a30825c3c51f0a4a25e44c28beb1656307a4afc7b312be00840698b87054a313e12782a6989b2e244804ba78d521adc361898d174e2622625c7af189307343638674988f1cf417e87f4988b0e443424c438c821eea620c0cd025602fa5f1c1cd0d8e1904391867488a7114422948f5805200945f1487191ea212603b884910e130fe46a8c22987b1edc3824c0b895a302a61dc343076530e63a887fe986f16a44014c3582560b82619c73700d130c65d78900985f2ecc5c14ba78052009c5d34c2d86f219ca615c7370f492c4e39d8b1298532bf446c4c278c5a1a12612c62d0d11308e5f589789843200c41a85b51309307e2da8802983b179c60dc773103130661d3869c982f1ffc60acbaf11ed2ee640d8bb91039304e138808a982323743f1885112912cae595894c981f158c2fd4c0d898625e2229c4530ffd302e2e584f898131b443ea4c079286240a602c7c116ed300e36787d298031d1c3464bff86ea134243ec93b10f92ff636a87d897f705e41974bf99006117c4004bf785260b6a434c077022e21a443fc93d10fd2fd6368896897e7138422e87fe97e30bdc16d4beb805200945f54bef890e1e825f6c37b00d12fae24984c097d30ba43f14be78bba104c2ad4be58e8201a25f1c56f09892f863af881a97bf250c4a04bdd8a0a1f5a1eac7c10a1620ac2ea862709f213f425784630fa60f541d94b91805200945c84bdb8a162f6641a87d697af1adc3e94bd5894a13ea5e9c50f0fa52f4636887d8979f212c4864bcd8b5e200a5e5c5e109fd2f2617b87f4978f1d1434f4bc1894e2f025e2c94d10012f0e20a855a978315f42aa4bbf90d21d4c03b4bbd8a162e325ddc75f10312ee62f4876701152ede39a87a4976b214446e4bb389822ec6483892911b5235e4a188d6975f253c4a64bad8f6e0a8a5d5c5df09fd2ea62b187e2974f18b432f4ba58d861f5244fc855113d2e8e39a87f4917f214445f4ba18e561fd25cfc82f0fa52e76414899c97370e5c270845f0d092e66471893912a52e5e1d386a2972b18d43d645bd893616f45c9c39709c12e4624a84c0971f1d7c3d14b8d906a1f4a5c5c7c7074e1af428786a30f6a13ea5c4c94f12152e1e3d987b109aa135c1528155170b110c0344b8386c2197a5c0c62d0cb92dfe0aa85a30872111c3844b7d8f7a20ac5bdc5250fad2de624a87ac96b710e45ad4b77894a141427c4b758cee19d4222873900d12dce33b8675088a0df25b2c47116c92dc63ba847101152dbe114870a96db078c35f86a296d71d5c3854b698f7e1eea5b3c62f0e1e1ba248cc93f129e24625b2c27501152d8e3de882910312d8631786ee96bf10ec123806896bb088c1704b5b88761fca5acc7b9059a15525abc21905b92d56192832301152d4e412881c96a320945a7c76510312d3607180e1169524464948910969707740ef8b039606002a5a4c0c1097d2d1e3e283250bd220825a2c82510352d0e16d81790aa92d060958554967f213c4834b3d86c212f259dc4e3097e2ce659588de966f1c943814b3585b61ecc40d4b338f86191c3dd4b318f5e1c0a597c7590e052cb625e8b2b90aa2352594c6790ce61b2c0e84b278b1601a2592c2fb161d2c8e14c829b003d2c86382870b04a610ec0344b1f904a1fd258ec7590e092c6e41287f290bb21a441fc055107e217241cc83900152c6632684150e112c5e326864f003d2c560058055107224ec42d4b119622219a589c73d00d12c4649d88ca961f1ccc3988068961b104c2f1855296170c644004b09874e13d2583c36115112c162078354960701dc41e893d10d12c06434807695ff1f7c57ec84d12892bee1a483450e052be625784b1003d2bde0f186a295eb06fc1534af381a6135a578c1cd0ced) (q (ReplayFast.packedGroup 6 0x1b0c3d24d41894a13d269fc63f039a1ad433b4d3d8f8a206265bccb7142a34ee29289e497470bdc5d144b78032007425b4bbb8f862eea435c86b00ed34e63578672996f015c02d8cb70b3d34de39a8b1e9a6b180447ec8ff11f934ce00d812b17990fb61f689f49a6324643754d238f8a13e24f8c097012a147c697460393e217ea2fac5f50c0634664148a148c07180c2fa8a150f7a27a43688cb50fa527c65c388f68beb27c4301807d00f217cc2be85f493e3180c4f88a1517bb1f045ee49f19a32348c2d4855d00fa01e430385f10a92286442aca1d00f601e41978c57129a215449f87e305c60ba44f68bf713e134be06981089a5b2fd43f14d2b8e8a34a63ef8d2797ea1ffa692c5fb0fc62f7c47c4d238c0601f403c85870b2217c2690c6350d0933de1c38cf69a3f03341544d199a322852198c3310bf5346602b805b0baa177c2d188250c0614143e288df9a2e1f4a425cd050f75180e02d80570c06212c2ea85df0b3d212e46f860313f216a44258d19197d347618988069a371bf41704d19942a345e36889e89a2b144c3eb4cbf8e4a026c04c87a5105e2852425ca11143a212c3ff87450e8e28344818a14976f026c04c87a30fd61e7a481c09b013220bc35b87a29097026c04c894d12a221544258901142a20bc4818a090d862eda481c6d90136026403e807b0c5e240c35486cf0d6e27d43bb83611a261e82481c62f0f821b645d987d3120632fc3304d138e1a196a688c50f0fb1343e50a8d0d8f821f5a5e7cbcf1259226e49c889a9a17254c684c939121d341e4ab8bb5097933fe39287769677191c38148df8c06016c02b85a70b961692301c07d00f2237c30185f291bf016c02b88df0b4e173c2d248df91be1ef450a48df80f201f430185ed0a8e2cec2d488df142a27e467f829513d933fe41187d513fa15743618a09196233fc3b48a0d1a0233d44fa4cff8f6e01ec02c881b0e160b4411548df91be2cec2d4855d19fd341600c801b0ca1340e4708943125933fe3dd89fd142a208c67f8b330c7e28243ea8cb18d5232c267fccff0faa1b2c4f44cff941a27e44fe8a091a0227d43678cfe9a03124c1c88b3986c2138459c84bc99ff026c04a8cfd069e0d241f74cfd8136025403e89a500b6258c1dc838307dd338e41186a90fa9180e3018b3b812a2cec04b8ce299f70b8c3f14c21984233b2677c7bd0fad2cee4fc85a90aba025c04a8079134a2cec08480f29677037c4fe80c109262cea671c10713c9237e2a2805b00ae167c30185a90aba27944fc89fd012e025403c89a519c6124c04b8095018233b446a810710aa037c46f4ce3820202e407a48df91be138a660c07b00f20bdc193490b813602643ac87250f41241e508862f19b632c45d9865d12022154495890b109e1ef4329809b0132025402d896310522e3c3d18a0d0e8a1a141c3839113ea146c1f789f907060d1c249834919821eea427ccb119b628443178a1d19c62814290851713ea27e42498361170624044838855109e237c495894d11b61eb425e855d0136026404b88350f4618943a285a910120ac42714ce3943a28446588cdb0c5e194c04d80990b6a2ecc32e890110aa253467187a30e8a337a671c09b0132016c02c882f0ffe1d0c3a2879e9963336c508862f19de28743678cb113ea197448088551216338a677ccdb142218bc67d86cf13ea2e0c6774cfb9202215436786b713ea2834678849319dd33e624984bc99ef1d143424cf58a4e2792679c5870aa532c6508809b013201f403d870d17661f4435b8cb099e30e4441487bd142218bc46f890b09c21a142d48745103133be65a89f899d71384426c8e3109a32a64a98c5897671c3c6548a1890a3336c508862f018227944288a19176627e450a85130a4e27f44fa849306c2130446d884f120e19845c186a9195320bc65448518c5e1c3c42889f91767147c50a4851942a2ecc6758527140a27f44fa856f06c22144676c493097d33ae5d98a050a0a32fc4fc86610ade33aa671c6a90d6e338c5064ceb97621312674c5810fed2ece2858bb313f9339e42a894d18ad2f3620c855a97570c445e648ab8f8a2eaa429c8531155339620c855899c70e44670c7470d09337e2da87fe99bb124c2b78cdd097d2ece290851713ea27e424983611766198266dc1b9142a336c4f44cdd98521f9a661c8551256330a66dc099012a1b441034afd95fa241266cc7470d0d335e1af865a99ab127441c4cd390661fca481c90313d133462b787de999f1c3c3f04ccd8ade28125e2c3131789332e317871106c6196a664c6b7198f20bc3ea4ca9813602646544cc5905e1fca661c2890f59330614387ac997f143c28289f506c227e265ec84d12a6200241ec93d107932ee0c0885d90ba01da5c7c09b0132016c02c875f171e32ce3a1879e920706e4659890299731bbc3758427080132ce04c8095040e1f4450a49038136026465989030e1a1e943688a14996706e404c80950d52081a481c90303722844317865b196627d41b089f9196f285465ac51f13c932ce04c80950da6081a5c7c09b013220945c74cb18eee1e82657c6c10d39216e42d8054907716a42d7883a995b1ddc3cf483b8aa6280241cc83b107132ae1c884e099531c343d24ca786c2196c57fcaff120932961b0865b19472ec425e4be7895a2f9a650c20b0422) (ReplayFast.packedGroup 6 0x212a6c9c7f90f161fda6c7c28906320afa6c4c4a70b0e1fdc64f8b778aa6094c0a38b5b00d10cae0ba817916ed0ca61958085065135be4a288fb0aea35bc3f14cbd8642171c401490f997a243a6a7c3b108c611c43cf4cc18b3616640344ca58b2a165c0344c8380ca019c1804bb9854e0a8c0a880d896e70ba453d4b5596e600c433b48e38882123a030c62d1949015e02b87c1105230244d640578f82362402b882917721f046c488291b06015c030876704ce34f42ea8d4f0da2015c3e08d8916aa28f441480571b061f046c48d8f190601843b382671a7a17546a78b7919821e8414488e29a0724b43d648e38e4a1c344b58d03162632740aa88e29b230ef42fc4b798d862922030c0570f8236246c788291b06022c2f4817516f212bc1d984fd0a26018467186c3145d338e4148bcf8f821f5257cc7c118110f560e0867480c31f044148c090f82362402b808b0bd2363c0ba88291b062de425783b309fa144c5bb816b07aa2d5451387c100ae20a46c18d8f1906362404585e91032317c5e78ce318fa07b465a87b909221ed46c08779163e05542cf806100ce2be411781b7037221541b08a3e9b0320a43ea4bcf90522f3a671c8290aba2f3e6a18b1a96f320a43e085e910321d140ba8b7718be015c6c48b551906363c6c18ce309f213fc289838718760ecc1a787bb050e350c58f829f1af61f5435486d1145e32d45188a4514821a145e78b789a0731f46814c838f82362402b882909ba177c256881d1032317c6418767011605c40ba85550ab613fc2c58d809b1f1f046c4805710521d7c6b18bd70d6e206c2f484ed0d4a304e01f8c129b1b1d9c6c5c323103536262f38b509b0f0a043b387a29b0b125459e4d838f82143c6014d81869610626bfc36110a935ee361867a9ae312b42aa4d5384960c026a7c79d0f461cec2474d03996a28fc5228d031481343e252850509a9340e1b08b790cb62cfc4984cc18f1a123c21f87f280af20a43e084dd00ae01646878b1b0fee340c6a7881b060213746878cc10fed353e41487c11a871de43ea4d039052137468787f705ee27b267fc9d9011533c63de87c51565338e6a784fe997f006c00e8cfe996f15542ab8351083132d6316862f15b931360a3855890cf24ec4334bb7868a10625cfc685189a196a596c02d02a22c4a58bc7ad1a061382485c02d00621362471c4a502a20bfc26a850514cd215625e8bb10cbd185642a8d0f1a8620bc50486150f7a242c4718ce3120d185665b88550b0e27e46a18a09105e343c2c08a050c2a28342ae8a1d176e16d43678d0113e9238e65b88550b0e27e46a18a091a1e124c30a8a0d0aba1ef45cf86a90d9e27d41b08b2d19e1215665f8cb5196e32fc2be8a050c2a343c2fa855d10aa1b0c4718a1d12831ef441487d291c715742fa8cb71a1e185465f857d140a21543618a0d09ba356c4fa83911432026c04c8097012a01ec03e87fb0b6a25043cf87450eee337c32089530ce624e426788e309ce037c6a949418e1a1c8c508874718c2337a42aca1909ba282458b8a0d0c5a356c4fa839110aa25043424d5b8d9e356a4a0c90d121e250c49c894112a6337c50e8b630eb2284468cc70f0fbd2c5e50686a90d56346242ac74516c62874506809b013221546b8879e90ab1d145b18a1d0e8e28442da84a70136026403d805912c6269442a8b171ae31c343ef8d47927e25364a7894d18b12c5e3d087cb1a8d21563678b63094e258c4d2805b162e19341bf84d7015e215269dc1db0d1134666ad89f487db026c04a838707220fb265fc5f50136025c02b805b0b4e20d469d862696470b8c3f346158c2a2c8c35b8cbe964735c450286150c8e32dc3df8d0f0bea015c4b189a500b6157450c85a7094e1eec6bd8b231ad2346450e85b510a935f63ab869c9af7191c20a855b1ad20b5c5b54d198c2a1efc2fa87691a3220626b8c6150d6e026c04c87571ae135e661484bc91b324e446c4d71906a1e8a658c7691031185635b86150f7e015c02d8b9f0fa620d42d389f113d91a5e34b820513d118566878cb11af2015c02d8d710c2a32d42d34d719af235c2482c939120935c650c809b013215746b887a30e8a1d7c50e87df178b24fc4a78bc49af31efc6878cc719631ac46588a089a1f27f450a8d0f1a9b144c4f24d0f942a35344178d0e9adb35b44aa4d0f9a1e27f26a6cd4d142a27f402b805b0a0a142c2d34d4d93da353450a89f193e227926bbc7010ab535362fa8a150136025c02b805b1a9a169a6bac6c30fb135ce3a288dc9ae3026c04c870d0f421e943ab86af14221c3c5044d6f827617ea44ec8ad1139351e3dd87030e0a10540d98d469adb24443424d6b8e020b826b4c07900ae359e05d812c9acb1f1c00d83ad01de13fa65bccb71429358e4128bba9ac30e446afc4e10d0a357648888e49ab7026c04a89a500fa0fcc1fa836b0771353e1d9801b003a0d3c67fc29d0f7533be4a98c56996f32dc6ad8cff19de287267fcd4f0ff6356c65b8bd71a2e2ede04d809900f601f45db8cff0f492f5e3df8bd69ab720bc6a74d599a161ffa6a7ccb71a9d355e3ef89451aab24e447184e09aa704044f24d5183c61a7a6a7c05700b6168c2fa8a150136025c6a6c8350c4d352e41686269a930e1c2704d47964608aa6a2c7c509e930b63628c2c9a871cd404d8099105e))) (q (ReplayFast.packedGroup 6 0x254270fcb5b06aa111422187f2873700e422a839b001622e270ec56d06c612f270dc62d11d5386652e85ab14b521d658088750185385e24d84e29c2b385470b8ab90b7e2aaa70bc5af0b6a2aa270acad1156e16ac5624e1384361c1a708c4d7068613ea707cacd0ac62b02706c5e70bd2005a705c46508de0fca704c2291865381e1ed83e10f3d381656885631589380e1378273036d38060f386a69bff08a46ef87049bfb377c3814dfb811211ac6fcc70b12ce08aa6fbc6b90d3937d6237846b06a93596020803d09f5356e0bb80f29a0711bc1dc4cd98c6a33625b6cb6d191b2ba43878ada991705cc0964b6d95d2274456d49e190a228224eeccb513b31c3c32d49d585d2333a4e8c62f0cb5273618c8802805f02142f9402d805e00b415345ef8c9e0a543dd45eb8bde021c2f549c9810601fc2f949c58f021e2c38149c1895219343dd49bd82ee03d24dcc6490d3926d614a87bb03560a8a4d8c2a505560a540e9404b812a012a4d6c9a90b4613424d4c4d702a613424d2c29709561eea4c7c5f50b0a263a4d1c2410e09267e06981029317006414b898a933701940964997805e00b41554993808200fc3534963834e258a4c7c5470b12259c034498b819a261e15382a5049e074a4c1c4a7082a10342a3837f09a125fe28d897b8d7a1f624bbc41506a925ce28d896b8d921f624b3c703048e1c2a4b1c24303a125863248c8a92bb12bc6ad401f92fe007a4a7c97b12b9250e4cd894e927b261c4a1493b932e24f249cc99f127524de4c98938926b25dc49b493392de24d2498c967126524be4c789309257262c497492592d624aa47fc973124923ce4c188fe91df1efc5b648a792c623ca01dc96111dd00ae015803a80430084453408b805e3232025c02b0095011e0158046809300ac0244043811a00cc0214017802e022a00ac0150115004e009808a803f270400f495d937a007a4a7c9dd003d250e4e4801e927b276400f493b93c2007a49cc9d5003d24de4dc801e926b26c400f49339352007a498c9d1003d24be4e6801e925726b400f4925936a007a47fc9c5003d23ce4d2801e91df268c00f40818102007a03fc07f003d0106020801e807f00fc00f403b8076007a453c95d003d020e041801e807b00f400f4055914e0152005c8a7001501de4798076908b23cc4224861924a2182423c925108d210e492884291a3249446848c7924a231a420c9371081223649b888c90f724dc43d4877926e21da42cc93710b1230e49e88c2911724f44454875927a21d2448c93b1121221649c8884868324e41a041a39272068a475c9431a0523a64a188ea9143250c450486f929e21ba456c94f11d121964568864914b22b445248e791fe23ba457c8ff11cd1eb649a87ac910f24cc3d64885925e1eb2437c92b0f5921b649887ac868322bc1a041a3910a068a432c887034501de437807690c321b403b405590ca015242fc85f00a9211e43080548017211c0054845908a002a421c84300152106420800a96df193c5b74b9f8c5a2e7a030c6ab00c1322e00b8c8a969b00d45a64b4b806e2d2a6a7c0411a9d02f605d80bc9ab7005c6b24d33896a34ca649c51b1ab5300631a8c0097c31f0c5f04bf185262fc25b8c64b19252dae0208b7081cb00d4072427b8c8e2daa048c09104f506ee01381ba873300e41cc439b80720e6a1b3c02906cd0d96014836496db192c5b640438046010a23fc09308fd11f6049847c818700940614dc18d9236a2646c2431b810cae3e0832a91c7026c4714c3b808230ea018c0311919321e0188c86877301041dc43b180820ec21dac04107690ede02083b6876701041d9438180620e02025c03b0095123e04d848e81af00b406b40d9805a036206dc02d01b50a1604c82848317025c0c5418f812e063a023c03b008d064604b8190809300ec0244b6580822d92077c03d01dd03ce01e80f281e300f407841ed807e07b20f4c03f03d103d601e80f486fb00c41be40dd805a03720ecc02f03b1063604b818c83d700fc0f541ef807e07ba1c1c03107050dfe018837e870b00c41c241d7805e075a0e9c02f03a5075601781d483a300bc0e84bb7886e2eda182c031060937ce36587d89be305542d38def80ce0c225cac4130aa524b64a1892d172937b63ce84670f4924a62098474923b24a448e4deb808a0422633c7c718cd30663e38c189bd31f1c3dd4de78b7e2a6248dc943123537963de881a9bc7086413b4de182e60b6a6efc7270e5201a26eec22105b1219e43380769bb7091c1164dd98f8a175440e4d2187223482190c3210b76200a431c05511e6218a6ebc5bf1bab126c2704dd38f4e196a6e8c7b905b5373e2b18a989b9b1e7422087a29b971f8c6e4cbdf11c120f641e800a987b30f416c48b3926e22ca6e3c22705b122c6466893d1161371636a85270fb5370e36a87d49b83069c0eb4dbf808a03fa6dec1af035a0b626ddc0450a4e041a6dcc5630fbd36de2ae85fa9b6b01141fa4db38a4e1f626d8c24305b136be0ee86390d0d2f4e3e086d517a536b63a387fe962311f458880769b5708a416c44f78f6213da6d4c7c11a21369e3e087d89b4b16a427a4da38bbe20826d0c4ad0f75367e36587d49b3b10441aa4d9b89362a626ccc48d0f45365e4a987fe9b2b0ddc3394c3385c20b640a38b2090971ce461940bd817a) (q (ReplayFast.packedGroup 6 0x3e527ccc74710013e5e23b83ee9f2b16fc2714f938e8a1c127c8c17f10b90c5e18b885c9f1f16fc4014f8d893616ac2714f8b8ade33e27c4c49309c93e1e2a98f8588e61c0a7c1c76f0bc620827c0c8210f0220724b7c28d093223aa228c60108a211f2016c55d0c3d00364b7800d00593dfe2b487e29efb12542b484be9ef71d7c4104ea98a0e3aa2774cee900853de613a832e9eef089c19182e09eeb20b440c4f7382d203d27b8c6bf0fb13dbe1ad88409edb1ebc3e94f6b8ec609ac34f4f6983d21a9a7b3c74d10cd3d96363867a9ec7129c26c4f618b5e200c29e830b02160b6a22cc4591ebf0cec2004f5d99f60b6a7adc7b110313d6607184e29b6f17942a9442b885210ac67c405d8a2213e2008c17d1b6d003e2e7881c801b0044007800d00ba24ea7abc2270e093d4e5ef8f530fbd3d563ab8c189ea7235c47586550979265e3b0869e80bf05e40b982dc80bb25bc14989971ea6017c02e882f060d3d4e3d98011001e003460489249ea3396444481ba9e9f1a747a6c6a30ec607a27a5c109020a03ac0c64f498c6218cc41c4f47810e0eca7a2c6250fa21882601c52118053d0e084810502d206327a0c089064d3cfe1b1835b16293cf6437893e9e7705f42fd4f3988d6156279bc16d03191fa638d82ef0fd11cbe397872d00d13cd606982a49e67019403187429e631b3c1fa4f2f872a0e5c5814f2d85fa0bfc0344b858fea1fcc17e82ff17092e763fa87f30cea05545ce490b9216161c3fb87f305f20bec22280689e57139447588e09e53048c2ac4f27928a1f82792c34307713c8e1868a809e431ecc16d82e1048a0c2278fc2db048a0b8212cc2590336084a6edcbf705be09b46ed4f1d839a19d24c1c4a710e215f475c85551306156278dc16d03150d9621183649df73bec32d4f19940a0054009893c9afb191c6be4f1782de03ba78ac6490c9624da5f6c4d509ae05545f64df98f6e37e2771c3751dc53c4e00a8017007930e62e08c389e231d5c34f4f0f89f611bc61d4f0d86f634e2785c4950a793c264518953057a1b7c4004f07927e22b429d4f05914a252a781cbb5110d3c062498a409dff0f3c1a1837e90e3129c2be84d48b9321c42e44efd869611a41d84efb967e21b25f2c73f17c917d677d8097013617d43144efb812e026c3134ef9807200d42724ef780aa234a584c50916113bd63df86b70fb13bce2ba82ed0fc53bc647d8d6f08f6216a777c3451ddb10dc1bf4eeb9d72136263ac51b0d920de463a86769dd3216442f4ee7892a12f2772c38b1db104fe0c0813f0bf53b8e252850309a13b8628384d4842b129c2c384d48343068410a496b8a4e25aa76fc6750cf21b241be4edd894a129c70a4d6d8ea20e3c6b68c389db70de426b4ed9893a138276bc105020e052c0c64ed58a26369a769c49309c125ee293897a92ff1efc4bf4ed18c5a2212767cc8b0ab13af675e85529d9b1c8c3394ecb92c61c22764c0a7057d3b0e2b28ec29d8f2b943178ad69d8b193c3dd4ec3821e14f2760c8e90a853afe0b980be9d7b05cc2ac4ebb87ee1c0a75cc145015e035a75bc14509b13ad639e87f89d671cac3fc4eb184121c12757c2eb0fc208e415e4ead886a123a755c9ed0026005c00a89329b9f15bc6e74d5592a60e446aa4ea9894a135a4d0c14f0211002e20188c900aa2684005415d884217e2053c15d014e045a753c01512493a9600a893a9d47228415f447b8ae611ea750c74715bd1b8e282851f1451085637182149d3f10342474e9d86f219ea74dc37909a13a6624f80a709c53a5e1b984d09d2b220c08b4e9390fa216a748c91110d92fce2e28bf29d1f17146298c389d1b1efc3534e8b852220e2744c7f70fea1d045934e8786c20f1260cc6b918313a162da8e6e9d0718fc3208ac90e8e2b2a740c497093220f273fc6410ce939f60d6822a9ce7149c7394e7b89262ada73cc511074e13ea73bc10b0aa939d61b084c49ce71b243e94e2f8a4e38ba31dc4970c762212738c64f043e1c12737c49309c5392e2b88e4a9cdb124c4424e6b802e004c01f4e698dd6109c3774d898c7e1c8c6c44e678c821cbc33c4e658c7e3626357867490d304d412d886896ef1fdc3f98b770aa9313658787f49217161c3fb87f304a6129c4858d89189a1cac39f8069028e05442ac84d91cc711ac5db4e619cba0afa626c5870fee1fcc12984a712163624626815100d22d6c2ac80af1915313612984a70b0e242c26a84d90a3611141bf8069068a313272fc8cb08f9397645289589cb70d8446c84bc9cb3125c24c88388adb15b423d4b3d892a157c59e4e578946210272ac71f00aa248a729c5050f821f4a728ca0b139e2172727c7471615393623b85f89c9706042fd447b88f617e2724c6770ce609440e84e47992a123a722c4a3094204445814e439182216a720c7f516b638fa650c8a311da328415e4e3f82aa167a71ec6c30ce938ee43b88809c7318d43a388eb12a21ffa71bc471076138d631f86b10f7e1a7218ec6af0d390c6e18e831b10b9210e42188789c5f1efc7174e3392a60a244424e3182262c52493c6b70fa91d5649387549c5f1af43e945ff8126023c2ff4e2d8e4a1fca468c88311a211f2715cac7155a16ac55d4a019402005c009801511e538a61b3800b1169389e3de881c9c4b18b4319839a9c4725444e64e2191d6) (ReplayFast.packedGroup 6 0x26e4a98c511cdd025e3e784d080b71f043dd40598ca617d450286690136026404a807b00f2016403e805b012e1d1450a86d10f461e7c417870d0e8628644f6820510a207bc7e989e514022da425a84b3114d27962b18c610c29214604c8095040e069410246158b5e315a1f6c34b0765025e50a831310021b4404c809500f6254c1f6861513da081c10281bf03de27d44fe89f1012e27e230ac5f5140a01ec03c807d0b5216d42d789fd14023aac25686151a55025e62886d1012e025424984e109c627941c380df0fb235f442880fe93eb1b446a687d887db314446c86d10c2a1fec32985f5140a01e403e87c10f7e27f42f98a0d0b6a18b481186ab13ea324c67a83eca0471efc5068d090132025434381db0409408624d85bf1955402617885790fc50d762bb835d097917d650a89e50a4a20d42fa4ef78a761f7c1fb870d0e0536967a983669ad312cc3dd4bf3970e2ebc5f94b41896a2d026b0c1c7055131964a9895111b22f7c63284bc9a5719a42aa87bb052635a268bc2e90fc133f620a855299b70d3c1d94ccd904a2062659c72519a519a63348a14976715745f44b8f82560b7a508c70f0cb9278638c87de920f04e4481cef708f9213e466847c8d2f15a43ef46698d2e282431f86410d86213c3348099012a081c4f448df8f5e1f52427c09b013201ec03e879f0f4a20a43bb469791be185403d807900fa016c32986971a562784327864d114e0334755483b9222255466f46979076194c46f809b012a016c4fc901f0d2e27d428786cf19f91a5e68b86968de3124c6b046979076283434b88df0c56026c04c884f13fa241c249839112061d143ac86f11abe28743d285b5106a2812481c09b01321e7c3d1870d0e4a20d40308ccd1431213e6a688de90771a5c32988df0c2a18ac03e805b0c8e192435b8a1119b62e3c4818419176628743a2884f0cba27f4480850b175e281441d87fe8d2f237c659851b13ea1aac34b8a0c99671aa432988df0136025402d901f0d2e283435589f50a1e33f234bc6a90ca6026404a86470d2e240e04d809900b2016c4818cb299fb33f41a783ee9a571ed428d901909b132b6293851b01b9237e3da86151a5627e426888df0136026403d807d10523694504863f0c8219943338cac9b4b1ed430a8d2b13f213441a487af00b6194c62d837e9a57237c30a87b50f5e18ac04d809500fa016c25c8da51412407c4178829106a3cc450c8a1d140a27d42b790091a5628343558d01194e27f43878a110c9e193445383b309f603a44f24d2b9432282404d809900b2016c32386b714221d0c5d98d2b0f3d407e1a48382a0131ed43d7809b012e01ec03c807d00b616a4804862113fa281427a84f90b5e20ec1a78a010832155432780b5114d20ee3da883a9b4b1904508863f141a190c46f87b50f5e026c04c809500f601f441788290d8620d450c8a1d0eee1e7c50287470e1a199c2b78f310fbe0ecc49f8baf19be1ffc6d289fca03b04ac2ac48df8f5e237a80dc56f194d40661a4837ea02f301c470501586923f12809c2891d21404624d8e211f1d403e05c80b70f7540362548e96a0170d5c3394c6586ae31943ef46a58f5e1a92804c09b012e16a42da86211409401e0838109015a03d21f6c07b00f201f402d89f9092613841f6835707060c1425e83470abe154c500500581a61352801c3f31e4a0fd2800c2f71fff0a4c16c4fa58f863e92776cafb1dd93ff60a98031003603627fdc2290e113fce15382a302a23fca7fcc29305463fde17982f500d13fd614a8645054e0a8c33a867702a211147f9c25300d13fc64108fef8f5e1c127f6c7b305b60b840aa824500d13fae295804707dd3fa647389569fcb12947f24fe78c8a19e27f2c50509a13f8e223815500d1395e2508e569fc30a4c79a45979fba165c6528b131fbf0be43fa4fdd8fee1fcc17d8b129fb72c3c17f87f69fb3123428a861e9faf1aec7eac1e50d3d335e38c8cd6827711ec2fc85fb08f204ec42e4fd3852e191c3d9829513260a4c6fc834b0d3a1a9c7e8c6bb03d1198e01480270cc53f3e4b7828b10813f3602a89230e393ce62538f39193d231e20188c711053f2e25584a912613b664f28015002e004c4984b8587c200c219cc3391db100360068b84921700344854f2d801a3cb2789c00d1e252f960068be48e5f00343974c4d801a31325cec00d17392fb60068bec96ef00345bb4e89801a3a22735c00d1cd537fe0068dfe9c1300347044081801a02024e4c00d139137f60068dfc931f00344c7407f801a01fa01ec00d0079020e0068082807f003401f4d65801a3592020c00d0081264e006899299830034660484b801a212a652c00d194930ce0068c329bbf00346ef4bb9801a2ee264ec00d1939323e0068c8e962700345894b27801a2c9a5afc00d16bd2dd60068b74965300345944069801a01a2590c00d16412c3e0068b0e964b00345924fc98e8a1ba27e3c15502920b727e2c44506fd3f0e2df87fe9f8314740804fbf886e105a7dec14702593eee31a88849f7316446694fb7848608aa7dac149025d3ece32387c30d4d3ec62da85f89f5f209c3f94fad831618927d5c6470eae1a827d4c6d10fb53e9e323876d1ead3e963b4881a9f471c6c17787e08efb1df43124fa187223e7e24d85ab09c13e762f084f89f370ecc27f4f958936)))) (q (q (ReplayFast.packedGroup 6 0xbec5f2510b87f22172884c2f91981441e4128fdc8b2f20cc2cb4d318c5e333c3878d30a20b0e4458b510392a244064508d8ea1ff087416c50fd8eb61d7400950fba1f619343278924a1f71c0c384826f21f31d6c7534b098f6a1ebc58450f7818e34aa7f1cacd0abe2b0202cc0591fc53fb602c8fec9fe701647f94ff980b23fe27f5c0591fd5165e02c85969fbb01647ee4ff580b23fd2006c0590019242e02c890a9e5b01647964be580b22f92397c0590e5d313602c8c4c973b01645ce4bed80b22fb25bbc05916ed3a2602c8e889bff01646ff4e0980b238226fec0591bf9005602c801480270164009401780b2005a706c0591c19330602c8cc0909701644254ca580b23292619c0591865377e02c8dde965b01645964c9d80b23272647c059191d2c4e02c8b12964f01645934b6b80b22daa5afc05916bd2dd602c8b74808f0164023404980b201225b2c05916c901a602c8068964301645904b0f80b22c3a592c05916493ed616f82d902e23ed25a5c49709322d2a87ac059194e004c00b801500821682879c75f0f86281434e83a5182543c63928706a1df01642c4858500d143b63dc84a909560a9c0df803ca1d7034c0a6814f1e6a1ee426a50d981a64362086c85f021a21aa508c62f142143a632586491275439e32186451275439602c8f2d0fea438e12882a89d4b016400b8ea499ff01642f185e519fd438638789dca1bf1ed4222844709b1437602c81cd1e3a19dc2228ff29d371ebc3d88e9aa1b720d46c14ff780b23fda86ccf35054e435e12790d582aa0c1a869c25304a20aaa09fc5f9027e240a868c56f1a31433e02c8b0f0e09433627a84ff0a2203ba3bec77b0ef93a9e02c80171d4d432e0e682a6a19311b4863c4ad0ab622ac2a990c58292411a861c0ad01dd37860bc8de0871f0e3c23c83c68a2b135426c851506fd163e02c858f0b2601a2860cf0d10bd42fe40390bd9a16214285dc5850ab142e6384870304de08aa85bc059002a004c00b88fea1631c0c8588706a16b1ebc4098702a16701643ac8dfd0e0e206c858c64f215f09b41154fdb80b23f6c3f950ad82a60a9274dc05906f23a6c33986771352111c12880689ee31efc7b84d5d9aba139a75fc7b70f6a05dc75f50ab88d20d2c20b50a9803a104411650a780b210340348583023a1552852c7bf0d7e1a7a5cbc6c1172d24ce14d82991265428e3ba8820a08f05bc82348f18296062a2bdc62f199e1c3c68c874f0cba335c0a0823b108e20fc4788b010b76170c2bd50a18d661a7a84fc12305bd42761d184f4a1371b4c1f950998e8e299284bc6d31e5d425606380e90205210e42180c2a12701141f7509183ba06ea847c5d9169d423613f87a0a117076c42840ed81da01fa844c8d919f1421e0ba80bea10b1c3423b879aa10715bc2da8d010926254c4a8895711b231445ef88fd19f233b427087df0fc63ec41b1813d072e1c6c481508188c23ab283fc31905120ad283ec0e700fd41ee67387dea0f3090414250778156045283acb0b17ea345a839c1e3040541c628584f4a0bf0d8482f506f91d625444044d279a4e3462836c3910e8e2e7a835cd1720d32fd44e649d98c5e2762833c415076141961c8870f173d418e1b090618722417e3558b9ea0bb124c030505b8d9e14841f550598512413a82bc28914a9415621c8418a0a716ac2fc50518926413e79e87dea09b05d4193504b8ab6154c0a4812ca093018c2d35047816a04b280ac059103a405440c4f1380b2004c7894dcf9b9e2a6c2b48ab8a08b0f441eb8448a087088c16c5041860a156c2a981490886169a81fc151061140f602c8015002e004c4a1503b87e20fcc21e8382a073099c102501582ea2d927e7c35707e13cbe02282049cd709cc653c0591cd527763558ca680fb1aac03e46a58db22772350c059028a01a22d0c6a50d4116762ce80650b413c363d48fce994f18b46534e5180723cba708c4a91c2138964c68e5087371cdc786433d867a0e6a19fc33f1c4937ee2398dfa99c318d46704c1d8f8a30727ebc7631fad39e63e38e7892f71efc4bd4e018c9638027fdc64f1ff53ece3b48fb286cb0cec1b241a18472068273ec26b1cf90fb623483ec8ccf199c80a4fb7834e3eda78bc0b51e2d3c563238f14a06f016400a8013002e24ba63bcc77206540d61d28df6a06701640098017002a264a818c0c7017d304e02c8c129cd70054735502f954a2bbc7428ab4a05b16cc270502b86162002814c2990f7532ee0bf8cba982b30547d8501b8f8a12943dd4a158b5e158c2fc4a098e2a21724f4c96305b11a062738b99183d01e600c80d680b301e450a805913d102663408cde812b1b0c4a0405980b228243658099012a406a813c0d3054d40962ae87dea0470ec457b4ce799ce24fa80dc1cd040d374e3e187ba9aaf1abc34f4a1d8d6201ee3df87d880b3016450e8a15105201ea03ec62d203501ee4f48059143a28543de8c0880f301f403d80791d5506be0d781ee9a9b069c0e94d3b85ee1fe2695c51d09a933d606082aa992708a43824c7181a60aa2455c4ad1155283646b8c071419286628e80d31bd528366e984bc940b1f0c3af8c7093fb342469d49f98036035a4fac49310dd27c6696880093db147c77a48a78b6a124c2b78d5690a318b4343466985c606e415145f5834a074a02cc05913d1) (q (ReplayFast.packedGroup 6 0x10f43d04cd380ca019c18349b5879e0d0c1c046958d2a334c90b80152422487c76789b4a43f1914337920c936b484434a8cd3242e0054191919905921fe42538bb70aa616a414c826704ea0c2c1ab921f239226d4914c6a90da24892913c9050cb548965288a6b100629244a9890523c526d600e89b52441488e0e18254a4431b3c3d0843d06fd26d63e589b4a43f4844669919905921fe434a9217002a0c8c18583570d524824908869519a6485c00a864b241a0c8c8cc82c90ff2129c5db8553037216a418586a9243b2bac90ccad715da2b944018c311421484634a8cd3242e00541368275094e4844322837906f61c145db8553002a4864194521b89da0ec290cc26704ea203c2e7848f0f41485e0bc8171193d48467679210a42b241432f5213928e345a908c08519a6129c00c921107c213548fd9198a4230214669801d00320dfc032812d2331483e133827523a53b3e327920499a71a5400e8cd31d9e1914337920d002a04a40bc8557176e10348f6520d853209c4905c223036d47fe191832500293b3e6698695003a0d5c1c183050702019c1e78ecf0d721b3c0bc80150646088c609829923fe34ec906920b036d48363da87f9059215628ffc6a906163fec9044ecf9ff60c2c8db85570aa604a43d8801504ea0c8c70086cf2419334e00e801919a61ed43328383060a0194767855299a71a548ff86c519a5481613a826d0e09334e34a91ff07ba0f3c00e835707060c1490080650032005409682750aae1c0c90285590f6212b470085f30d9e334c185920d8d524822905c6d303b148268f08aeca40f47142d486a9240e197c4808baf1006294a903d1d915b5481600c812d0aae0054901c26704ea203c3d051ff803a0e041be86450cde019421b91ff240305e40b88556a3ff006400a8c13025a09b42ac87b9036d47f6044832ca3f7051409646958d2a47e60448087064d47de1f084d4a3eb18d434351f3954218d454f51f1895a35128f7ca71092629ba8f6c6c506f946e68dc8a9ca3b7178c2ab469581120a6434a8f3905aa476c322866f0d8e1abc8e351eb94a647ac8e289051a12197c8f351eb92a6200a8f4c9051a12478c8f3cad5155a2b4c54591e5872233828f1c6a514c9476e34a91db23a147865728ad715be2bac7cc8c310d4947668e291d91d433a8457251df95aa1d1c56951db9e72048c2538087003a178c8da840508d211841bf83e107ca35148ed91dd905a187a8edc069031a13548038eb903863fe28e0c08923a91a568ed91d10d8a178c3b291c10d29476e00e8305236a47428ecc80112a624148ebc65f15ad46d62f187652369475614291d3906e1e828e8c089239f021c19751cd95de2ad42da8acea37b46f455651cb959216d455751c98c962da28e3c1ed036d471665a8ad50c6a2b4a8e1cab715a23e2c55351c18cde191414c8089003a12b43dd85530aaa1f1c20282d506fa06dc36681eca37f2acc2da8acca37b16d456351bb8f921eea8dcc56f158d46de2ab82c90ff11a563378645053200741be8437087a155c23a82d5076a1a540db4c1b8f86306a8dac553094e0e0c1c0843d079e11d28d9c2fb00d146c61ed843d06f946be3e384faa35b048c0a882dea357004c75251a9888e1c0a8d3c069081a37f28d2c2930e0a1c9c6ef909f9fee427a8d1c271065d46860b780b501e90f061c88493078222fc443519f85360b8267ec4b319f9467648d890ca2c300548b0519ba23e1fda8ccc4a71e722edc2ac51978f421e6c13182410d8e0a128cac7af1bfa377c776519399f212f424a8aa8a0e706fc83951918252327a63cc48d18f1463e36390dca31b0a44437518b8ed220828c4c7bb052a0a5c0205187818204228c2c7b7054d460e0e08b54a303141c802517f8a0e45ec06984d508863304796917d83920aaa774c1811dd1215e42b8042a2f7034c754517981d213fa718c10f1c6145de41291249af30d846bc51158c7e44528bacf05057d45ce42d887d022945c63b38820968b1d9c5a2509d8a0642728b7c4d71352035a631c75f18c545b620a8702a2d70eb40205163a2be458a8b4ce6b0d45459e1d686a6a2cb099c3d0516382f211cc13a91618026005c49c515f88e605e413a8014a2bb1d843b18f12a2b71e8c3cd824d05094566446885ea2af105485c5155875a0ebc0098040a2a7005c0098015003d454687a90330d1e1ed427f4e7797d20afc2ae8e76a29f011c1f9514d80d20dec268514b8c96192401e514997be36e28a3c5190b1e13528a2c1c7054d450e02585290209429e2e890a6a2831d7489fc2810f3d44f660b85fca277124c58b4f678e0e1c0c0da822a8fe31d3c7b344fd8fe213f289cc0cf054944de17b8d3b09fb0a940678b1286630cc460f44f789ee13f289ac5690a8144ce3ca878b04a944c66878fe502a21114034512da25a1552897c4a7193e44b62a98123081a01a2895c7b50e16259c73e51298f8214146a04ddd85f2377278dc6291e36187a892cc9d223e4492893c51b0d9e2502892c7f50fe6166479642ed848a08ba175c2c305820a3c14882ed05d62c526acc7471ab23362891c1bf054544863fb87f3223f1cec7964e378d3e38dc351511d838e19e2112c2250029446e353869f0d660ec288cc7751035445e3c98622a22b1acc63b51138ff2444617d910f85f201a2886c7f70fe6) (ReplayFast.packedGroup 6 0x5e41934ca399460ca2826c0bf00fd328e02d8695241e0f741f283e108861d6457d8383099e161c87786d319460c9c826816b24db040450f4ca38da61d641368267240a1e8432780811316328a933cbe914ed483e2219267070947f68fe85f2865b483c196516584ea459234ac6950651499e2538eef1dda0dfa4cdc4f7208e156a34ac05b0d2a15f4221899b02f2203c40b85e32486499c8b2801724d71b3c1bf5267902e203c8b28cfe93371a54253805b1336006c1a28b9493371a54253925b00b6110c1bf899b064d49763879213167e1a9292dc08702e2494e5db855a9337016c34a83dd0b12129c044808504ea099c5db855b025a266c35c80bc933720343d0469580b60c149088c87003612cc34a855b13360ca290bc909176a481e5518cf915653bb600d8b958d2a156a4cdc179101e205c2f19165002d1a560a481710259016e34a805b13363bb4332866f240a2e541b99217240e4994041926aa40f44bc64f822105921c143c28254972b3bb43628b9502f2266c02d8eed0cca481434a925f24da11cc00b926a972b266c02d8eed24ba2e528b1cff705513bb6938926f242e266c9038eed24ca016c34a86a922c60dac9335163a42e49942d484a706163bbc93685590e8a11cc8b182d5002e1c2449a925b0c561ebc32390371012254c6848c4524a6454a938d26f242e266c9038eed24ca016c34a881715f649b49338eee9ddb266c02d869504ea09b49028eed24da1edc095840d1dde0b7c7fb86cf14cd481e9379217094e266c02d869519fa2d042a980810106481c777526f9336016c34a8305240240745ca8eed24da11cc00b9267070149b638187070f6a0b542ac4eed84ea2bec0404b958aa6155c3da82d50e11266e4cd8eed06e61a5490b805b0cca48145ca8dfb24d71b0c92dc01312752e569028c9f172a04b403190af0e0a1d641964eed80b6266c33292050d2a496c0bc8dfb002e3bb292dc05b1336199434a8cfd1ddb1b147764b95896a2e54009520382e201fc25a85549ddb497c92d837c9337480c34a805b1336485c196869500b6266c90b9203094e2c3400b801324d2205c77692678d9e24ea776ceed24ce0dfa934c4a70aa61554777923923ed480e34a805b1336485c25382750c223bb41f083dd09aa48e464f92030651266e18292010c22266c8ed85531bf611cc80f926780ce42c24cdc3051336005c2ac83830f6a496e03390b88c2309d470990b080b7016c3618610a36f342c7cc46118d2a016c337861124b646da931cb412466154a8dbd263236e0cba92dc08904da099c9188bb7203a156404082c902460dc492d5265802611ac80ec4b52039498e1918cff064646dc5a0923324823a9268fc2971a3d498627f84f50a263c5a92fc437068a0df292ec437068a47b2308c6110651496e12a8068a4b32bb45728a9115662b7c92acf99072248766858ce08c23184440b91b70bc6173c921880f22ca0c9a8f5c4b3096a24ea8dbc087176e4802746c6351c423e62308c6950c2212cc25a923100fe0c9a308c5550aa605c47a08bb680b7184425391b70d2a466409592330aa616a416487f905a6048c16a921706160d5c92a832f1ef2468c044826701020d0c1b5836f069201a412a805b243a3a340dc86a90da247aa92bc7471011485690a8952a43b16a435481b92439016e25385cb2486016c8e95255894e154c1919241102a005c3dd86510d6e33fa929c5051ac948ce5db8345010546de3089217094e46dc8cc87f3247208541f08eef2466154a84cd09914c541b656b8ae515d62a445598adf0e1e41b2927cadb15de2adc54a8c8d15c649361c88b9ea497493426a51b78c22485c8db832d04ea099c9258089249e49448cc923910e14946304860b0f41493e92185f30f4220dc687924da4724662925c611094e0224924cbb70aa5491e1a183b0a48b2b9c3a38ae0a477490c3d087d1106d46de30884a7233205c491c923b0bc6205c40785cf2486459400b8013025a01948db524387ba10f4247523b8c2246640b89239094e154c21b8345236f47dc1bf4ca38f2a1b4c0ea830304a918466518305247646dc3f9880f0c224804197523f8d7e1efc7b4523b8d2a328c308923b060a480490886cf0da20e041c284b3002e0d2403385590aa611cc16987cb050a1e8291dd23b060a48041859243247e46aa921c3051682154c259893aa4770c149009241002e004c1c092078d9e3a92308cca3060a480434a830b04ea0c8c1368267246215642a9812b0592048c16980810ff20d2490883570c220da4034825503721b3c35c86d3240d184635487a10f9620dc2e5860b0c2248ec35d9208a477012c91ad007143d1f2e3e587ba99470c149008695246a328c1968305240249044cd923b0aad328e1829201136a1aa4196830524820d5c4cd8ca2a483178c2a991db896612d40414ca3a3b615642ab80170026304c81e87b509221ec440b85cf129e3c6449b892b0d4e15bc65186a49337005c009899b070548fe2d485cd15da200c4a88bdf15462b5c5728aeb21a22b3291ecfbd0ff148ee40787f2a46b0c1434a9231246a154a91cc0af23f548de45287aca46b099c13a92110f4248ce4078328a46312cc25a8080a45f13ec2f9522d95b62a9c54a8aef15c6323403e8ad0a4572db4577521f87020e1400d899aa4230f7421e83849d9f))) (q (ReplayFast.packedGroup 6 0x384c8dd52bb8176110c77f837f07ba24a402d8759190e43bc738928d099e3e0440f87af0f662714382854d043646ec03f80bf01ce287a8ddc0131d4d02c68dd86d307ba0f8405d875901621ebc3818705081a0c1426a92bb10161e841319078a577155493486a1015e4ae6738807e816346ec1f086d300b602ec3ac881b25721edc4e28705060a06cc26a80b112494ae602d80bb1f0217948dd86d307c21eec3278a6725624ade26a9005019a24c2958c383060a019c669855903a64a9691c82a8a3fb01941c184d501a2287a8ddc0bb0eb23bbc1bf87030ab236dc3db923919a60a94533498b956a2b846558a92817702ec253832da52a0e02118cab1159648d460f40bba54a1a44958898b07c24ad41c18067060a15640328c8b003208c435c8d0501760cb4369805b03d646ec0b985dd253a1fcc3c091fca56b466410a92b382e648e24c5d2a50d224ac41968eef06fe0e042ac80650ff2322c64180af042a262c35d80bd09de1f22618c35718614a9e5498ae1156a4a3c6228d0b101130c62d486a915da29f456b8ae515d61c3c4e68c3113a14a96953832d06ae1aa495283570d523bbc1bf838115da019485d8c8b015e02ec95986bb24114ace00c806703a628ec66982a893b30c644ec4f738212262c7b98104a4572b6c5748aef24562bf468c49d994ee276453d52b18aa64a4c18252af91420ba46c752ad8a02302a955c31114ed4aa61888a78a54f0cb41ab86a925464a9635c920915d94a8e777837f0886154a947c31114fd48d61888a7aa41329f418c9208865b016c19687b1094e12b47c08383070217942e7806507c20f94369818d24690cb61968b1b0d23161c643432d8d220f841ee928f0da60f9402d832ca53b004c096528f8b9e20b430f924b8afa321a196c32d0d524a742f285e3176e2bac1ab92a3251e492a951cc870706156403292391e6e4a0a94ecaeb06ae1aa48209293251f15741628945120a4a3c56b52938aa649a40438bb6a51f1a9457241b18ca206d400a81b10ece206c8fec79504ed1e1638786a5167e484c53e469180b60cb4777837f07021b5c032843d088642ec8da8db70aa604b4009876705021e8440580bc865b1ae43e1875f1dde0dfc1c0881b1042019403390bb0f2a17942f1812d1ace0064009823104ee1a443dd42c5a4ce1f8c68c8b7280b71e14361832d0f0a4a4c259834900b64a8c877857d1946496c1a18345251e0cbc368826723fa1f2c93582c4a51f0c8c947929d16c6119c00b52a38f0a016c221929f8d9e0e1294cc5cd08e94a4e3c2805b0886494a942c4a722521f0494284faa4d70a4c94952538d8649aa3c2d253065a12cc651925b253219bc02d8785164e0be493c8b1f065d49e6136826704a91e1694c866f065a494c2598ca324b60d0c1a2805b08864a7c2c1806924f212cc2ad82d5059209543cb8784a53f4a6402d8443065a494c1a283430966328c92d8373253e12cc191928f002e1194243855b0292169a651c349068a12cc384920515f60b542ad817919454a863e384f4a53b0c8c2f18016a533494c1a48345065a016c94c90ef2536016c94c8587065a494c1a283430afa43bc1b584b324b64a7494fc83723fa0cba94ec4b306464a3c00b87970f26119460d855b0dae0b5416482550392299a94dc2210e114a6602d8443252f0e1494ac6d3149d1e16899825522ca1e14948c475002d4a3e1918325002e178c3b28474a4a7016c2219253251b1b1c369837ea50b1774789525b82f2496a940c7c70f760a6c14c8d64a4a7016c9408587065a4a3433786af06f219942be928521de129c5c2883723fa3d1c19787c9010e04a40bc929124a53d1e9478f47065d47f604491fca51b016c221837f0d720f7477f9285250243bc2c384cf0afa129c5c2832d106e4594946928f0f920cbc0ba812902f2496c82687bb25224a4e14c81d4a09b1edc327904ca52308843dd87050f0a0b12947c32f02ea05e427b528da1de0a4c7fb91630486070c16f9289825624ea942d2850d8e4a22945c5df23e22d9469e5289865a016c5c29281064a4a141bc804b0afa16240c684cf25054a1602d92810afa0cb42c48325031a133c5c2844306fe0f94942528785260a92494c5e30ede24a2942c6d32507042450f51f18bbe47c28b1c29322c54a0602d926fa4de321a93fc1751e250b1616882c504a949f600e8b951bf605e400b4b8589922e12196c32d065149c666f8a708d2b1f2493d432d865a1a54332805b24fa1b0c938527d8a8e205c381527194ce016c1968b9524e243bc26784a70d2a199419692050cde1d64382824505521ecc93d8326972b12cc5ca527b8f7617bc14b807e972b006c20a8b94865b0cb419452798b9a181c3029165002d3bb62c18068865b0cb477681790b9e203c2f1801723fb490c8b2432d8d2a1b0c93c805b24e215f4776817923fa49e402d92710afa161c77685dd248605e4196527980b649c42be8eed0bc6490c407817922ca0c9a93bcaa509262ad293ac08123553d065509275154d3bb67a084b3068a3bb402d52759f322a7a939c15302aa0aa27a0c32900b61a543329271094e496c2be866f24e63d049215273a1de161c2c484a724b60c9c044827504da099c5db87a104aa156c4068303134a04b2938c69500b649be3628030994711cc00b46958d2a016c65185470c22) (q (ReplayFast.packedGroup 6 0x334802932b1dde1b5c02492a31d7a173449d81fd837e00540f0828103f94cae25384d5019a0354937c29306ea3a967fb806905b2087449d49b58cde0dec7fc4381a4de26d41f08ea507014c0625693010aa5182e2e6860b16b94ca62e78f810f62154a4dacea507021b3c4da4db78ade2a824dacea507021ae44da4c8b8526192c00a81e7044609dc17086930a9e1eea4dacea50162016c64586a9136a36da993c2d926470b8c87dcad715ca2bac701c6a515fa333a6dbd01d127634ec7fd835726412d7600a8ea71c0609943d049b59d4a016c0588c8b0d520d5c69d901d21f624ec7fd91c5136a484414991b51b6e47c45ae8553264a06e499187af03614c9656b865f242e2a8c575856f15994c8e00a876705263a9c13287a110161eea87dcea5016234ec908838100b6322c80e83570d52482c36991dd21f64c86576931586264782905c1290ba2155a752c6c30cde39947524ea7a4160052752c66f0cca02c402d8c8b203a34ec14986a90d8a1b1c1be8067087a47ac7539315263e12b42a985dd1d4a1ddc70180809d4b20dc8cb91d50f423a94040531f95da4b9c97c5315a03a3fec49d4ea781620a4c02d8c8b0d8a0df403291eb087a019c36386651d4e4bfc989c6a9261f4964576527585260a9a92cc31324b13a9e80e91a7138a4ae43ad92db1d4d47ae6db86c506fa10f433786650162407402d8b5d0f76154c40885e3101649d43d09197002a3a9613281b696bb1ec48f58f810bc6153c5ae8ea4a3bb173c8ee524b8eb2469a645c293086e0c147fb866f05b22fdc8b1812b0d42088410e9232816302c435b924b01624c4c253930f262a1b3c9298eef00ca019c221931f0a0a1f3c2a985591d7a322c2f98019017a02243ad9320805f0224017531da63a49c41188c570e8e472a990c22b0e0d4c7e25392bd09a94c6e3d9931b049e0a9298eca5112a6241452686a51491492e05893130a2e21c4987924b094e1b3c77792bca6371ecc1535319894e4af48cc8bb7010e48e298ac05b01624c4c9879314a62f2bf432d5315894e1ef4367925310523e0477780652176206c2f285e30ece4a72989c0b1261e4c463678380a61f1b0c058530da57e2a7a985d2c715694afe95f8ae0a6131ee42ac8ebd1acd003e3de882b001d35565668a9115da2acc9738d55183d41a68348be8992f325c5f45307a6061f8a982c7c523e2368c23883b2a6070ba452a530189de1eea97fc4ad0b96154a97ec31114d94bee28c9004a5ef155c97b812ca5f32b7c5728a9115462acc3a386350de14bd640192f524694bde25a8552a5eb1d1c95452f389f24bc623783b2a5df0b8c06082a8a5db02d401e52e3a5c62bb25e5c4ad17954bae3d88ebca5d329fc53a856f14dd4b9e8df8aeca5cb337c53a52e394fa0c6492c4e7b9cf62a9a970d1970e0949c6585927114e94b7e2e88c9f21f2059c96ec7810f06189296dc5d10aae059c3124f8788263e1a7c2c4131f094b6620985cd0aa54b5e2aa85590bc62eda96ac04903f94b4e08e80689b6f1794043805b1f021ec46db8555086e2edc3ac90f8a5a3004c090923ba47601a2967c14301fd4b361448b16a5972a7c54b8cab15054b262ff8a02a58f2aac2b78a96a4eb178c93a40b181624b163638a4ea2b345640dd52c3a06638044c952c1815a00f295fc56f15914ae6381826f0e114ace4e68a78a5631c1c044822aa55f1dc47095293837a06da91dc77104361c12917c12700fd462e3e1918aa3fb1dd40f286a69ecf20841e785529cbb07241514d418b963502348c4931df50f769499199256613521e7c46d176d02ee12282a8816302ec058869116360f741e7928d0da6019421b92a30ab23af43fc85a90216322c17190fd0e0e08245768a7d0d2b0c444e68e5d05810f763da84a71c5a0c144e243cf81764aec1e783e101621a4458d8e2d0ff21e0441983dd06ea3cb451d43dd8d220e0c182806500ce154c2ac8ebd0e063d9c64580b50f5e022491740b1817602c43da87b9094e0e0c1c0830500ce1b4c38490b9034e28ec66982a2844b193c1128704816302c405d86950886321c26790ef24960dfc94683dd0d7247f4042923b255e1bec37f8a3b24f6471c3d98986a38f0a540e191c6a55f494403f81270ab605dc51d8297017d4946327821f0e1148ee41b87a10482092412587050f6e0aa451d51fd906e47f43ae90fd0eb6005449251fd8f42090413f8707082646ea34ac0b101761a5494686d300ca019c21b83812546156495e8ebd1916006487e870704561354044828124a248ea87cc11d024e4ae40344695816202ec95d86b9079e0f941f090f923fa3af418286fb09aa4abc2f0869514754abe2aa8145015e411c0b384f7020e1f2493d80d6a3fb43e405d92bb07ba0f8405891fd06ea4afc26a51fd810a0e0c18280670aa617448ea50f9817647f43ae90fd21f147f605d92bb0d7202c41e783e100b64abc1ba84d5257a104c960864f0e0247f48dd81eb00d209fc13b52af95d60e0c18280650aa6156438185a90216359c823862b0f5e193c27d92b115da415c62b895312a2221495791eea57f4afc51d52c18e0a0894960821b23754b06034822b0196020295fc0d5019a01a47388924a57b154c9598558a5773bbc36b89298eae2cea058c0bb0162110c77f837f07ba24a43ac8c8721de4a3495d85e50a8e) (ReplayFast.packedGroup 6 0x487c2ac460f8d86145c1ee42b1835617442e6801704fa20d41a284b30ab2048c767805b001e0d2495c86b70d8647142e586d10d9e16a400e83570d5218a43078d97070a019c912829305b2261c17180c1244229045218493098223545d78b8710de200c1588e6ea44b0c2416c89f5a38a0a1c5288a4923c6290452189f51201365e41a835706de01a413f87a10e8a062c97d8a51249e47a46cb4de38f660b62314c34509661564091800f0d6e17442e68017106a1b4436185a906920d5c3548de3242218a43e787bb0526294c18992249bc720d435b86d1003a145c1b7862900d207ac3cb87831bc54a963178ae684fb06ac1a284b304fa154a91ecfbd2549445e88b862084fb06ac1a284b3003609f499e85591d7a48f2997c349068617742f09243265e005a99fcbaf170e4bd454a8ab715c639ec65551198f86446299ec1ab068a0d240fe827d258a4cf23c2c78515c94cf61ab86a914fa2bac5728ad70e1e484c59f89d0a6772a0457782e924414ce65768a7d15d62a8c99acacd266315bc83452f5a5ea1ffa997c7630f420994353510f8ff20dbc887427d84fa47f669d8a66a1ff1f0c8fe427d835612cc1a2855902460d240fe90ff0bbe173c75e85e3002e490c99c83430036016c3b38f3704fa1ae435d87c30d4e09ac8d0932f1ba614a4025829301b649b2997c6bb17c20d14259855902460d241b78069264a0b346e95325a66a44ca13ed33906920d5c35491c504fa4c940dc932f06d22bac56b8ae515be2a44551933115994cbe3b38069043209fc3d0933b04a909f699c876706920dac1b786d700d209f43d0932f2677202c16687baa6730dc403482190cde1d9c13f87a104aa202c1669042a66f3fdc16c5335a4d60b62999c49319554cc6387807ca65f08640f98254a1ff43fc996c6bb149d4c7e00b828523813b3e1318ecea1ff06ac1a284b30ab23af41a481fd0d520d5c87f9320a383119423987a09d9f08641378ecf00d143fe09186a90cde0db41b986af06e201a48e08017043209fc12a90659fee299a752c7ff15ca2a4456f8ab312a618d46848c4483fb12cc75e8f872572005a0d5cea503fa4cb47528cc50355410e33287ba924b1ef44148d8c83574c7c05881ab03fa3a944928e630ab2048c6f79252924b4c7c75281fd016206ac02d87f9124a498c8da829921fd24961ab8e63203a3af449285e30bbe419414c90430029419649b8943003e1aa436186cf0d6e20a44958935125e379438783910e8a2e7a492ce631d7a0d5c35486c30d9e1b4435b892505320b6411180150bba29445258a6114d6295c5328a5b21324192492c6d1203a249298fcea503fa4c7c996c553086e494a994cd6513914c7e02d80b1263e4ca2995c2d70e114ca675286c301621b3c777901d0356020c04081fd1d7a3aaa98fcffb0aa206c26b5c7b70aa235aa6d5c2991b554c4e0a880bea6230a6c49d530f8ab24c06167870883630a640d852f98bca0a6c0958f7724c93fc63ac8ff0a577292c94cc747149949be8368aeca4432b6c5748e0315dd48665248a511c062b928f5c4931c7147562e691d2a38316a42ee92f915d92d769218b5ca36b154c2aa8437024601a2874c12905c13c6e17c87f89d4b06ac5334db18c9640a24dac46f08e61a9a2a7c2990c963a9c1c0c1e700290cb610e81b683fb129c0fe93110d8607f625381fd065907ce0f9827683fb1abc25a893b016207f41f084a724be016c7fd86a9095a129c2949329261d07f6357866f096a1b140fe8381127602c4253925f06fa10f40338065095a0ed40d5805b0612482c3dc87b505b636f42a78ea70c3e1e0494c460b92361baa1c0c4b5127612b425386c524be02c43548ffb263e129c362925f0f7247aa0fec4b5127612b425380b10d8a497c3548ffb16364c3a0d8c22905c106ae058805b05260e040d58443099e43bc7fb8db122c506ae1c084a701620a4c0fe89b503620f8426687cf06fe0a9c3dd806703561b440e941b183fa1adc1c084a709aa0334802860b016207f44da805b0d9e3bbc1bf92a3217606c478d8ea513913c6e3e085dd07663c5c27d4ea583fa0d5c05883811a76129c4da860b200a016c36792a31dde06c47fd86d106fe019c75e82930d5217cc04484731d4a06d416c82e3149228cc7018a509d4b1b4414987cb050a48820d8c4a71d7a1354066900505261ef42f187bb12621ef47fd81b08c170e040fe851710e2035425392fb016226d4367837f087a20d478d41fd81620e0425381fd07c213347528eef06fe4a8c80e8067087a182c874893b094e3af469d82930c964c043dd8dd30d2617cc0448af523a943a614990e88c170e0425381fd07c202c42668ea525460dfc21e8eef1d7a34ec14986a9236a173c35d92bb15da261c2e785a90c96182c0dc8aeb062648628dac381016207f41f084cd1d4a0a4c777901d21d31b5c57a893a9d4b19bc645c37b22c507f60588d3b0702129c02d84d501aa033464581fd0d5e49bc777837f25463af4033843d21d21aec14987bb1ba64a0434991c10be507f61c084a709aa033449d80b10702129c02d900509aa035406689b51d4a10dc2a9837500921b5c75e81fd1ff646d42ee93129d4b0a4c7524c8b8702129c26a80cd01aa4014058805b136a4cac35c8eef06fe4a8c75e843d1276173464587951e354cae25384d5136a))))) (q (q (q (ReplayFast.packedGroup 6 0xd5c354834904fa3bfc27a87af0cca0d144cd929b262a48aa5aec219252119961a484a701b606ac264844304fa3bfc27a87b30f5e161c877805b06ae1aa4058928d1fda04ac2a68d5d2536087416c82e3243109f61a481ab0afa161c87784c9094e036c221805b0cca19bc1bc86c706e602c4618855b025604a413e87b31aba08740db81ed106e02245ae4d5d808200f427b4c318a9a0fb47f684f4869306ac2c38c310afa43bc267855d06ae1aa46ae836b069241b4915434986920d1457d8b1925361d14122824305564b9c8f64d5d8356161c61890ef094e036c02d83570d5202c46ae8e11025624ec14c821d264d38462ad924f1e3e0a6c9194d5da1de08846ae87b70c9e4a2478f4c318356161c253855d00b61aa4332837906e602c46188d5d15d609f43d982d905c61f8c4a28d0915be2bb45598a9123ca2b926aed0ef0e12153492793111e3d30c61b990ef094e110c10e827d25123fb213ec27d0536410a5c2c6c3253d27d612287088c5334841c88d5c81b7036c0d5844300b61b0c36786d124a60e14025801b09921624267857d0c5227d43e085e11c2203bc79b81088c5320a431449f58356036c36184430d9e0e142be858721de1b4435b854900b60d5c35489f51b2e16a42ae8f1f0526183c91549f58356036c36184430d9e0e143c2d0ef099e1b449298b19048a090c3c24605959e15168348a7481b706ac2a28443252e3e144fa805b035615243028b27170a036c8f38b5704ae08d42c085450b521574354836d0d5e26544eb8a13159a2b945518aed15be2a4497a86351ada255c47e856d1c963e442fd4b5785f22d5a06dc9f5035618142c0858d164e15147c28b850a92110c02d80da93eb06ac3028581164e2e142f185e5104a490c00b87672119036e94b801b0d520db436386af0a523cdc971804b05f22fdc06d92828f0b0aac51d46058c0a1e142ee92430bbe2e148f381ab088615142d381550a9216a402d93390bbe0b74131826f23a51e160d584430a8a18142d3815502a63e142a4855d00b60d5c35489f5070a1ae45758ad7242e1e145fb91e293eb19bc1558a668c0b06ac221858300d218143038b851d9e3e142ae83570d5209fc3d08745186227d42e785a915d648ac3ff895117be0b124fac5450356110c61883850da62e1476786070c0a160c034827f0f421d8c1378f850b96152402d83570d523c7c16e82f313e930c60d584430b0601a45c28ecf04fe181c30287a106da1d8c3a28f850b9e172c2d486a91d4a2bb22a2d1d50356161c2648b8506e63e141a1854523e230c22a2cf850356161c8ea8b8506e615f487784cf0b1213241b583490686007400d85450aba0d5c35492070bc633fc921876704fe1e8479b880b0f760a744de922905c6040c87d86bb143d48a613f86a924521a9c135825503722bac5728ad7058a2bf45085229a2fa1b5a903c3731861475602d81ab0a9243bc2218fed0afa161c2648b8506e63e141a183570d5247548f891e704320b7417190fb106e4cba8eac05b035615248778587170a0dcc2be84cf0b1213241b58f8500360d5c35489bd23aa33fc10c8f3705ba0b8c90386bb21f5481e025926ca3ab2e1402d81ab0a92110c7f6858706d60dcc7c28349068600742d4855d06ae1aa457691d5010a49bc35d86d703d21a9c3a28aeb15ca349c56b51d5835615f42c390ef0be6475412588372381475623984650356161c02d854921de0b7412091d49f0b2e141a481ab0a8e0d5c57d8f8525721d148f380172452481a935c9c50fe9481e2f285a90aba2bb43ff895311b2481a914cb850356151c1a492b91f0a005c2f28587163243bc12182450442133c57d87450b52157415591ed95d64c1c49f8baf0ffe2bb25c2c1ab00b602c42218b8523da0e0a5c2c4430a923fb45c2854521de15f49278f1f053648a2927c299043a0b82914c08119fe4ca213ed043053224ea0d5c1ab04fa0d142598552a27729fc5498ae1156a2b3c55283910b6a0a2489d5225906a4b6a910c51f2009487e06c89868563471415851e78bba178400b4ecf8b9a174400b4db785261eea662cdb715950ac64828d090cb6479a13ec27d198a0ac2314c7bd1d9d0ac60d583450c5209f436786d10d860074158838500ca019c669930903a60f761518a3a8563016c0d5834504fa0d240fe82b10c521adc36886c306ae1aa41ee85050fa21f3c6cb8ecf8bc6179440d8767002d365e98e933a87bb09f40d584b3068a0d240fe86290d860f72314c27d198a0ac413e86b70d9e1b0c2d481ab06920d1425983571d7a07f476786291b2e1f3c3dd8293243e48b26cbc27d0d861b3c314838500ce06ac25983451d7a3b3c2ac8123069207f415886b70b52016c1ab922d1b2e1f0490f82930f961f5a90fc3132451365e35b86d10d86007435485f3011208b498f922505261f2a314c1ab04fa12cc1a28ebd1d9e1564091834903fa0ac4368805b06ae0dbc0348d970a0a18a26cbc1ab068a12cc2ac812306de01a41a4827d1d7a3b3c0fe82b10da21b0c1a1805b06ae365c314c62914a53b3e2f18925002d365e3e092850f7609fc10c82cd24d60952314c7fb0d6e1b4436786c30b521aa42f9860f05263fdc3e582d904824702307ca5123d233ba158c27d106a1fcc0d58345069217442e68017257209f415883450966174436786c30c1e) (q (ReplayFast.packedGroup 6 0x4a26944855a8cc70bcc0e486648af72f7c60384a7097216a438792070cc61d1c3a68a0b139e15ec5464d719dda187c3128189028635c429753718da606fc14a936f030a047488b8555095a4dc274ac7ab09323d440ca819710a21ff43a982c3057a218409b8e94a6df193c8ea936f00294dce0dc8cf4a2af007432691569f2712d47c953718a5e033c153536f8eba089267bc64d082a0d5467b8dfca5bf129c033857d178233f496f92390a2906f60de821f04a94db60e484b50aaa4b640578127002643f410d91850e094dae326841512cd4da65f48a78a6cf2fa4536529182463bb4948814d0c494d962068ffaa6c710340a98068a3e3253c2b7893ca10f0a6c8f8908700254d86326841523aa3d5c119535fa15a01a29aec1230ab5427e149909f00d1422e73892930e8a422a2a5c7b50a964a6a901c1ab24064cee245933aa407480c0fc8ff8a6b70bcc141935aa4070a4c9a28ff726b601a4776812319fa0b7c114826d24060cba9adc2210392095294bc2931fee4a5a2fec8cd0bf94d6656f8ae50e8e284c4ca8e430ffe342c1a4516d9c1224ec326916ca6af12b4095829b23e22f9c17085e1044e004a704c64f053238229aac29b23e14d4e18a8316a6a311f42fc45fd960211f40bf85fca5133fec944502ba68a40ac50989d7132a1d143a98b01107e04cc03485a71ce22d0449d534f8e324c9c57e8cd0a25f43bc8975223843e488a90bc64d082a485a8fbd0ef094e486406a91f6a69b4864034534585263fdc9a2534b8e4e103424483750b0a11228fdcc9f19fa4c547b190f923f5241e2ae8b27097e17ec2fc8235120d4d262448448a3674d146ee91b2a68f3cb43fc431b9de60c6a9a2c2db05b2048c99e53438e4e06ac99d49778c9a25da9a0c5b90b762c0441f857505e21f8a99ec22100d14cee393840d0afe112299cc039006e1a2299bcb27225932ce2c08cb2a65f103422449e18ae62782689c6a906ae344c02d4d4d8486353218bd009062d4c9e1b187190cb54c9622b8f5e9c871ffc4a8891b17be254c4828d2714221a946678b67085e08ec0a084551c863d7a991c1672643050c0c5531f8afa3f62903c91b17be34649038b66a63b14042685315819a3d8a759d315039e2c9c7595315849e1cac32081c71e5a103485c531196162952984c0870ba232da982c91d12a94bd62ad81490e5d4b8e28e8af3894e2bca1ecc4ff07b213e296dc1490ab511fe386847e9dd74a0c8778eeaa433129c06a92189f2704842aa43c59092234c1e2447f9146254c15e880104123e4a1e2c3c5078e10a423f529f8cda016a94bc2df0df240742ac87b909660b7c114893aa52344b42ab87b90df20b7a946c24705b14a161898aeca50743bc64f526f952649b6541856f151149969328b40a4d7048c4cd4f919f224902929c5e3169d493e54983911569490e17c8b26971f0a6c5c7522b9a76073c593522998c2200290cd0ef09b1352e149812b1a962d0290bc39f06a9484696084d6a41312cc2aa85530246102403452078aba0fdc2a951f182562d0478f82db0ab643bc77681550872169a1c1c963070607428f6c7b905c13d5e3ae8f56a3cf48146e34eed8afe3bb28f2cdf105b9475e1f684fe9f37005c7898f9aa3ab104c3ad8702a3a7134426c80d30a6142363a98866a0db0a4c253801902562d040668d4b0b0a073c8b150499e3e43ba80fc24f21dd357e3a38d5e9f23103c0414eff881e005a752c0672091352e2ad84391fee2d765fb82df04da08b24cdc24f06110f860e78ff88707093c16e434995be338457241ab80b61adc0d542338966005c094855a83574cb402d40db8f8e2f2a02dcea500b502c617c8b1e80b702c430783050356110c1c184b301b60d242ad801b0b1a016c09680851dfe0e141f0899b164e407c2ae8233163209149354233870600741ab86a9238a08cc90b8a67001a3cb489981b923ad016e058860f060a06ac22183830966036c1a4855b02522c9c17c838524223bfc02d86d30fea1e045ae9324869302c40d58443170a02c430781ab08860e0c259801b070a0f84908830501b641042ad85831f220d2409681671a950d2602d81ab088602c430783830966036c8208eff1f220c142ad8129069220b400b90438ece207a7c8c1ab088602c430783830966036c8208583060a156c00d838507c2484480f855d06ae3e4409681670c4e2714354920924553e460d584430162183c80f8305070612cc06d90410b0601a494d83570d524c827c2c5b5152d3b3e3e084fe9d4b06ac22180b1170938461888f229b2f012c07f4c3195d62bb464b8a7c8ccb0a4c151460f8d864b12058c0db00b602c430787bd1f01183e05880db0356110c3618eff22521b3c368857d0b0e43bc267855d00b60d5c35486651b2e1e143078a528f0b458c1498243266d183e5248a4314a247a430789450b6a34645654665816206ac221878484fb18b462240b184fa06ac332858721de133c06d805b06ae1aa47c087b301620dac36b8c3114ce072499182a898631d6457d43498eca207c3c98474816309f402d80db1f0206ac26484430cca3bfc8f8857d099e1624058837f251a3fb41f283488ccb06ac1b983790afa016c13e84c9260a02c4267858901b6110c7c086c71fda012c1a4d1a102520634936427d8356161c87785890992129c06d84430aba) (ReplayFast.packedGroup 6 0x4aac7cc413984b232e2052c165149e1b4c96286a9014a2b5c54883170ada29f409c8a670e4a06ac9a38fdb0f264cba09cc58702722a8a2b6c725035632cc3fe87251966444a18bca4f0da62a449628ad715be02940b287250d5225d4551865f14fa04e418b895318a24ccc55984ad0aa610349a38a6682730d8450989950db21f742ae8b270b0208d456689cd12a625444ab88d9141a23f4262856d0bf604e472a465f8e4a4d845d98b27266e2d043da865f127532ce59385470a921c7a430d01d129d1ff620684490f261fca38fc2f904424a6c3db82de8cbf1fcc11487810e0902960b280a5196646fa052d2c515ae2b7c0b285a90e4a293c36984ad014a33f42aa8553081a104c1f68e2d0f0243e49b791ab1276048405a806909fe086c7f740a58da62a442d4897515460d8450989d7132a1aa429a855d164e160411a8acd0b7216ec5d98a7d014a0c44316880112a6254448288d91a12228432f8e95097902962d48b2712ea2a8c3698a910b022b342dd85b9046a162c2ae862d06c2284c4eb87250db21f7435487450ffa1d4c73888611092220c43c89231ae2228c48288d90cb6131425e871f014a014c0614d7194ce2ecc53e84ad0a6a3cb462381c92266082410d828905860af408582e717ce156c08b91ab082a027403f4bb385061c949b082f926e125d639281ab094e161c64f85530ff233f43f98f63081a1e0435090f905f248e2428ca850b6a2a2211ec093011e18020b2d2c50d5214d40b2823d15ae4d64575431b92ea27cc54787470ffe390c90e423d863629f43548a4f02ca2bac56f92c515ae18b411e84a710a227344a989051a12344c5338f63262a035495e8cf7081a01a46ef893b043e193c14a908a90a329f42ae9068863748543548a4f0da62bac56f92c515ae18b411e84a710a2254c4a889051a122f7c6898bb320620c6c67ad1d314cd0c6e354823d15be4b1456b862d10a2254c68489051a262ecc18d9357127635c494b431b949e4b1411e8aeb10a225445ef86a915be2b5c31689531a1224146898bb320620c6c3ad875d235605e48c8431b949e4b1411e8aeb10a225445ef86a915be2b5c31689531a1224146898bb3206233d449d901d081a0c6c53350318aba43bc3f1872905060b8c9b84851a42a08f42538165149e1b4c96287ff10061d14185929702560a6c9aa93571e3e00bc877926510a205dc81885310af54a5e70484a722da24ec3948ddf082a43bc7945215949e1b4c5488adf258a08f41e38ab307221aa40b28ad70c5a35b4509899523c2254c901cc511a1230947728b4d09cd47869428802a0572d343444e23939a29521e3c57d25fe3bbc1e34d7183621de4094936e99eb193c1148b6f053237fc382841300c61c348978b810bc206e46098ea69767129c20a8cf7024616242ac43c78afa129c98e408d812602344fd8391078d214602d8eef1e52377a18dd08d063515ee25384d0863743bc9a2909f00d20b5490c929700b508f60b292c5149e2b7c56b823d14cd0c5e4e68a7c847b2bac551823d14fa388c551862d14fa1aa43698a9106c2301c5ef865b0e1a27344a98c5126662acc99a85cb17660c6a11ecaeb0da62a4411e88e112a21ffc401874506164d14393916d26664d5c559423da11a1aa43698a910c5a35b41b08c0711ae2f7c5c193270cb606e411e870d062e254c6289333156615ec566856f0fc613141718cf48af7172c90143179426275c4ca87ff10061d4c18b425d89164d0a0b2d2c5149e1b4c354853515ae2a444288ae502ca2a8c56f874715d615ec4a892851001059656f8ae50e8e2b5c575870f1426275c1b0807d20be4784352924d08b6059448085c91712097466c485194ce214425385a9149e1b4c9628d7121de33f42a992a3081a4d326b8ca4f0b5221446b892c50e524b7c0d592e71f2745ec51a4d71a11a44ba428ca67205629f45518aeb149e1b4c54892c515ae2b7c50989d7132a16a4354853505d62b346b885350d52293c962899513ae284c56f8ad70da62a445758aa3205629f41758acd0b52214418dd1571f250bae1b0862d269e15bc03e871b242a0c6c4a2893f120a2364684889f05d548561b0862d12a6254448288d91a122284175cb8305d612f27c9c1ab1dda3e4a428d02b14fa2a8c57585a9149e1b4c03181c910a22b349738ea50ade12b42aa8553208e0fb427f87af0f660a8c171824516421d1464c4851846a29f452786d315224b1456b8aa306c22b7c3168a1313ae26542d486a90a6a2ecc4a2893f120a2364684889f19ae2e0c17584bd110a15e4147915885d73d4424b8195032e21443fe845f05d6058474a4bb3846a29f43698a9115460d8450989950d522ecc67e936d1a2e402449d871910c6064c738888f0e8a06ec90a8b0aa05740ac5334d718f161e343948d711bbd480e9b081ab26763bb4034912d1682048c3da893b036208a49b7816b25ba1c12815caa315d6293c3698a91258a2b5c56f85a9211a40ac386878b0f1a377c03e9291159940ae1498a4f0da62a449628ad715460d845758adf0c5a16a43549203159a4d3c2b7807d0e3640ac4a98951120a23645ef8b83098a1f8c0dc92eea11b1ca49ad431b8b7216ec779831b10b64234400537184422e3c0de893a9f274cec03493711f2624ea815c5a926c2480c56692e70b7216ec256902b081a))) (q (ReplayFast.packedGroup 6 0x127c11b8211108a223c0dd43e78f8a368a1c7c1d50d522bac56b8a7d05d2333c4a28905127e227c6848e0306ae2b7c7c98a4f06bf2acc3548aeb14220d5c25386d315220e44690835f184a1d2c3a48cf5061629f457582e91426275c4ca90ef046a0a2415f9091111a04320eacacd15d629f456b8adf1426275c4ca80a50d522b943ac81d507b22acc0f985a907ce206c3d7830d05121b5c45d88e1121a293c3698a91072232ac7728c2509ce127c0ee8b4d107a215c1c746d785d22f7c4508d17057a1c3475843e7814a16a41ec8ab315ae2b7c35483e711c2243452786d315220e4461282af09cd0f9e0528cff04da099c2f18759094e2bac56f8ad70c5a301c5ef8d131a2e2fa4386855d22ca0f9c6b841f38eb229f457582e9103e2064934830b0f5e377c3828703240a42cc1048415102a0a2415e855d114a252c3f141d5814a2b943ac84a715be2b5c31686a90f1606ac8fd890d0f2617942ef880f19fe4dbc0f986d72696075490c91f719ee4abc0408547262907563c585e526de06ac18181d5263a07f499a41f395661e543c586a90da62a441c88c2503b609dc10d90ef22ae07ca3c9c0a515ae2b948fd890d0f162b3453e8aeb05d22b7c3168a1313ae2654354937b15661e4c7f88209061a0a2452782bd0da6228c4528a91120a22144a5839119ae127424f8d171de6309438d885b03ba20e23c9cae50f1602940d587930eb242d45278ae5172a43bc738893b14ce072414b80cd054d42d60fe932f21694dee0d58f939f26299a9bcc1c9130d47ee3c581ab0f261d6453e8aeb17be2fa42ae81fd265e47ec9bc85e5101e33fc9b78a4f03e71e4c3c581ab265e129c36991d3060607ca9bcc1fd03561d6485ad0b5193d47ee2ef91fb14cd4dde14488eaa6eb481c3a2881ea1830e54860408d941602344f95371952e2aac8688ab4a3af3bbc2a946ed802a005c49540b1a20e2c9c39e80b087b3177c1ec91d688b334643528ccf0e1e2844014842f05c6050411d82d910b6082446086eb08b21bb288fd11f151541262a49048a0571d24815536d803610629b3cb411d4a352a9b2ccc515cd0f6625687c5243a0f649298f810ece49fa88fcad3153a4ccc5564d939636447c6c9535b94f229c453691ef19554d6604380890eca0c9c40f4bcda53a005c5e6534fa69e1ec45bb534f90321de458d51d7895a177c3e2921d24a63e043b391d71f354a2e2e784ad1bb21f1490e91d72516494c3b385091f35475e2ef817502e2475c2ad4cc38926330a4eac2c525d246e44ea8cc4a3af1f141ec91d6a4d3162493453439eee1ecc6c6533b864638240405269894e155408e926922650f9e1f384d0a267129c2aa923909b107ce04081f300d2032c7b141f38f2a44cc10d81f2a66b4d2c2538081226601a409080cb09a6055c28e818ea267086c899531d8bca178c8778547255e46ea85ad0f924723d8a74fce9f0bc6123a859c06500ce42ca74fc7591032207c3d790b523aa3a7a977d2ef263907f6326841503f935de3da812b1aee2e3a98ecb2716354bfe38287b705c14bbe03187590f5e433c1228b1ea5bf1ebc6b58f80a433018c90c51f7a3ee01a296ec7b305494ad6549926f26cd49662fd91d8a43b177c69e50b3a49642cc0344977896625da8dfcab526162fa453848158f6220548df8554a42b0c948ff80170026253a8fec0e9007942ce3d7840d216547665f48a74a37f43e416a83269a570344695519da57a3d8a8c8cb0f0b1a463659287f6a22708845c750d384d606b40f7508b8256020a818c51d09a134ae2538d2a9fdf10348884f198a46033c0c48dea9d5b07240344e9592ce44ba745d0d321dd395611481b69c9f052c0a682a49c87288c5f48a368e3f1cf438f4d718f423ab43834d058e922d323fec5dd0bc21ff2659c51d2009327642d8e59231a20e25d9c72726c9283610e81c3226502960528aec865b0a6419648899bbe4dba3fed36f22c224e41138b8e8cbf0a6416f44ef84da0b6a1e3ca910afa129c56b8adf0c5a154c1e383f715661ba48ce8d2086930304676419584320b620b2c587193a38b43f98b13165a051c8cc8f6281af005c78c40bd9bbe1d7470940a5a58a1aa452786d302ca02948e28adf15222b943a381950b0e0d242d48dad12a634246228ab30bc2035c32f805b256a46643c584ef017a3ef464e465f894e13442b6c5071469035e2c384a71fba1e2c0d587f91a7613447b182fb09de141c06b838d9a0a0a6c3dd434982ca06542c384a7014a2b9456f8a4f0da64b143548c9f0aa62ddc0858eef0f161fe4171834914fa440c3fe43498b0e327c7b184a709a234ec75c850724b106560528ae515be293c3698a91258a2b5c4eb8995238a05943548aa306c215b432f85a91b5a35644a98951120a34245c189d1069206543868713071a47f44448a7c8cbf1aa49628a4f0da602945488ad715460d845728adf13ae26548e2865f14fa1ff44a98951120a34245c189d1069233640ca8713071a22260dd8f5111123a2c47547fd9c9e29f232fc6a9258a293c3698165014a15b45488ad715460d845728adf0cbe1ff46d68953120a274438691fc92eb224412c47fd8ada4b9c256855502462c4c8fe465f8b2e05922b6caa315ca2a4456b8adf13ae26542ae8b27046a4a141b08f9923b2254c46c8d09097a33640ca8f50862f) (q (ReplayFast.packedGroup 6 0x434457e89d096e7016c4ec86d114a20c5e02d86c30d221b3c91692bf238a1b4435489d5128a24fc4828d09175e2e9c99c831716e62a3c97e8f9896e7493453d8a0f16e62b2c91a8236862f0c5c56a524d86c21c3c3528b3f128e33445234b6da38a2db456d8aad23be46f43784b6d86c22db49268ab115964d9492ec5b51a0149363878747056249344a2930b0fbd2db68e18bb116d9276602d89d9094e15f428b861f09a21e340d549d980b61b0c36786a913b229e45698add153e2a34570836124b94afe5528a6f15422a74553891925a1276602d86c30d221b4436786a913b21f042569071070e29045288a49257e2a3c54a8a6d25164b463879074a57f292452683610e1e2e7c3a38a5293b3276452151e386c2478a94cc01b01dd27668e292d114a64a6451f928f188a24344888c0713b24bbc2498361257e21b2977c31914dd4b863e0850b095a302c96fc4f525b70fb486252d1a38a294c94c8a3f121f243c62252bf851229da957cab70e8e2ac294ed1c5188a24344888c0712aa20047a0836116d94a5e84c8a6aa5172a3c3a38a94a3bf477c56d491995421d1c553469180b61b4436186cf0d5220a43de8e2707b2494c40c87450ece1de40d58691094e0e3c2ae85850b122f340b8855b07ee24649458a42923329e45698add15c21c3c5b389191a2d4a2e8e28a5125162514162528b9a124a2a348c05b10521ef440c83d90d861d148e286d10d9e1aa45218691252e0a2451e4691a38a29e456e869115c14a5e780929590da2444945cc45147d417e1c8870f20bd4a26253858716ed49a639f858b0fe547ee5a891aaa14f429c40f469195a62a7c5578a8d0e1e0d841448690a18b154c862855aa0a315bc828517585120ba468b830d22e939b67368ab2a3ef1d040e28678a35311b420c516d94de47bc25f50c9810e006c207812d0ab542d6127814700d142ce530862d14c5429e2be838ea0273bb485385529fe311c48644f9399fa3a9420a8cfd25ea455a7c0c22525a20202758c58921de1cbc73382430e093a7e20989669d2b2c8412283069b4705ac0ba81069b2710348d44d2180ca111c97b405ba58a016a682c82502c933de192807f199712d49aa4cc38e72212c0919282993b19048ea4a0d8c821d6439190b31d3e4b82483ca9f257e4da2447c16702864a72422c40500d1205621c855a8daf1d6439181d4871f327c7b181712471075632092050e0a3edc33c405b814a0754058805a86bf2c9c39e8fde80b702940ea835f19fe205419185df0b9e16a45758adf15ae299c149838f094e1b5c02d84450e863fdc0ca438f959a2acc551856f1a020e3a40ac8150f16377c0919342902b089c3b383231eae4b7c383449d99fe1d9c191929725f20a6c824435f814a07545758adf15ae12747c087b10f8a33c49aa835f0f1620b43c081ab159a45b457286d7154615bc4474459980e2f7c48d84588daf2b9457581d515ae1b5c53391d325c628d236bc6a90dad127605281d515d62b5c191832523561d9424e83d924a63d6c55987af0f662114551885715ca299c447855d168220542aa488f8e1e2b7c82e838e90af104c0f992db161921160528323064a46ac3ca8844902b154c7c881230592101440a8068908b2b940528323064a46ac5758ad70d521b5c5a08c9f0aa63e4409182c9080a01a4533881583860a8a3cac4131d29127605281d506460c948d58aeb15be2b5c3c5882d159a1e54551849d15ca1c3c03e838e893b47543da849c8f2b02940ea8aeb15ae0c8c19291ab0f16129c24e8ae50d521b5c5a08c9f0aa63e4409182c9080a01a45068a668daf15742c28d19128a24145338a1103723fe224ec41326c24a220eac0a503aa20941ec8ab302ca2a8c2498a7d15be2b5c3168a13132a1aa424e86d70b52173c67f8acd168a0a243ca872525dd1b5e41281651546124c80986d6893b02940ea882507b22acc0b28aa3092629f456f8ad70c5a284c4ca86a9051212742d485cf19fe205c56687930f2b2b94442886f162e23ec48088d507220e5c6658a67120e364a3c9c26d21e2151c716449d814a20949a78b27188e299a1e3c8250eb21c94977881886bf3e043d8862d103e1b5c3ac83c7121907ce6ef91d483ab2bac53e8adf15ae18b405281d50b9e20b49458ab303e62a8c249835f103e1b5c7c08759121a1ec41e3d37515c90d7e174830b051222144518945057e333c5f4810b15ca15743ac8f5b0aa907ce05281d5105a173c5758ad70d52129c2be8bc1263e07cc2a98ae51dde1c3c1e38745103e05c489941d5959a29f457582e915be2b5c31680a503aa2a8c2b787e3127e0d7c1ec849c86bf2bac551862d14fa0ba4566856f0fc624fc3c0835f07ce12766618ab286bf1aa45758aa314fa0ba45668a1313ae2654185838f046f18b42b787e3128a2414993893f113e23641b08b8300fa12f4262871b0f56125c15f82bd026a065c64e41d594fa2bac1748adf15ae18b405286a903aa380c6678945127e3144684889f046e0f64559835f093a1b5e354881f0e8a31141c7d29515210d7e5278d09120a0d7a11bc1d50d522bac56b8a7d05d2333c4a28905142224fc44f8adf0c5a02941c78236893b16a45278ab31426265435486d315220e446908359184a341427342378f020f9c5598a7d15d60ba44eb8995061a0a2444282bd093a) (ReplayFast.packedGroup 6 0x47c414b80c526f20a9a23fcac90c5a2b3c54d8aab0926149c54486ab06c229d418882e90f6a0a2423f50b5892618b45f48c9720d225143a887530b8e2364442886b097a0a3c1488f6e862f4c3418b486d85d621b45708ae3261a4aa49b4893f175e307c7648aae90db0bac764886ca10b117c15282a719a642d2782c24f00d13b2601687c10fb2143c958486d90da29fc5528ad915de2ad48e6862d1cc3124c66dce33139921b6175802d0a6a21b4974930b237215bc2ba8573154e16d4174906b0e3623d43ec87b113b31554085860491eb25e44fb885b10fa2a9c98585b5139a2544450895318a20c4447a8527144d23d6985926f25960e443d58ec909cd21b6175802d11ea1f644369238919f233c23e48f5a7061ec42aa810b11ea27644b889ef26e629c24ecc2e917d23c146c7486d8a4e21b447ad34f150121b6926937d0f562762302c56f154e0c341448c5905d239821e0c4930c5a21b459f83610d5609f41e0865b0e8a421222fc0af028a0362175c55d0a6a23d41758acf138e280c5638a9b14ea2b4430291d90c5a0ba41888c9708be251449f8753113e0a2447fc2bf110a058424985c891eb00b42ae83170f821f642898a3085d744ec3e0802d0fb244ec75290d50aba143c1758a6f14fe29dc53690e100fa29ec3868a5522ae12b43e085ef11fe0a5c15287bb25824b8466d42eba276144c287855d0a6a23d45308a2714ae29ac534896d135e27ac35582eb20d123d689d850f24da23d4577899d13be286c56d8f23152a3b3e174823691eb44ec2898a2f2276144c51b8ea521aa44ec287831124da12b43e0855d05d22fa464b8945127e1d1c46c889f11ea4cd415f810b251617bc2ad83ed082a3b3c960803d052e0a92945d28b13a6283c11bc6ab046d4cd614387ab16932d24152526da276144c513513b8aba44ec91cd38326ea4e149a7513ba4da15749c19375266a3a942ae802d0fb21ec48209239147644ec0228f3107e212143cc83b9040e00740eb52398f661ec43d78ea521aa00b496e82a302a6169c2238439087e43142ad9239010e02140b38fb7020e1c243bb879f03ee0a12936c55d270649b49ba527194b64c74534526d8aba4d0a4ecd26d13b21aac9385383a6f629ba9bed37b27064dec9c38ad925564df29c3d37b270e2ad48e693899a022a4a9c3c31126f94cd62ae802d26694d0e18b934f2276149c9c253358faa1f0418b9335268625c44f78a7114de2a0453f8a7726aa29d29a1c317270e2b3c563934315354e1e18b934f227637149c2534fa69e2bba9c2ca3720d216d4514513ba6f60c5c144913b27072b6c73d9381952a4dfe316836125e944ee18b937b05120c449be8ad90c5a44ea9bed26d13b218b41b086ab25ea0ba4249897d13f626fc11b537b954a2a9c98e8a96a66b4cd418b537592e227bc9ba8a70862f29e4570831715c54cd699a8acf158e2a6c53a934395564764316849326854cd699a897113de29c45379375950229fc9b9ca7726ab420c62c533594a24cd49a7cadb1cf62fa4316934385123cf299aca43263b16d4834524da49a29da98ac447087e1e9297eca6314b2298452d905d14ad4be600d84b52352156a97bce8924d23cb2016c05b0da200b297acf03097900b651d805b005a4bbe4178c47164e4482880c10b22014b96009892aa5631f0425685550aa60fb49304cdb8c9e12b48628ecf19b611c495852e187da3b3a96fc4a70afa145c26852db81e602fa968c36115294a9e124824b05513dce0328067081a15fc80992f69df70a2482846ed80261bb2016c05b0da200b4525447f9df6221423f4317a39641a2016c05b062e317c0168b9f8da2294a016c02d00b6243e3688a50805b016c367802d173e1b4436186cf009628ec50f869181a6147c7b9402d80b61b0c3688a4900b61b3c34892e1121e1b443678a3f0da2290431688350d520d84521849320ae288444283c10a4a251423b802d260d243e02d86d1147a016c36883170d221b3c97086a9147e290c188862d106a243c3a28a1f0a4a4a9c3eb87af1d2a160c0c48622a54f2eb43168a4124bb0d84617828710de240446a8b8326e61302617c361054a0a8c06081b9185d3c060d2803e93b346f4834469180b61b3c34889d9249a1b44354926d0622291c17492711e024972936d26d10a241a2938c2e90622315492ec97d13f626fc11b8a9698ab0e4462a524d94e229bc5368a7525d249725d6cf011485276602d86c3062e1b443678a3b095a1f042f789d907da156c2a981491d4a377c18381d3175a42e2812c4ad25be13e24ecc4ad0f8217bc8208ecf24c225dc86285552582103475285a702aa26c2348c05b0d860c6e3688a48862f016c3688a4b00b61b44528831b0f1606ac02d88350fa21a4436186d10d520c5c25384d10aba294c4ec82c5127e2ebc5b9c2310e8e49c24ecd129070e0b144a28d0919c2293218dc05b0da2292c5b989d90d22016c36191c50d9e1aa418d8aef248a2f748e692a686371a4402d86d10636294a5cfc4a7180a4b6c894431b80b61b4452685350d52016c36789d90d861b445b98a49238a2e7c18d870f0e8e41d4812431b90a20c6a812ca71188a24444aa92e4973f44a41c38a4d0e1e1d1c6708b9f121a0d5c5ef90251fc92dce4ec805b0d861b3c3548b7315a62b2456e8a9f151a2b843878361174f)))) (q (q (ReplayFast.packedGroup 6 0x17fc09d47fd8bbe1ff2843c12b210d471e3d791c69ea3018c9484e8f872e3a3a6aec5811ab93ba60138f5096bb0a4c5ae402380463ba28a8cf1322a144de1499136a1cb019c8724ddb8526376a758c6411d61215e2f18856a67720949ac478580ce1e1298cc4cf263149f6326927ca4c31f04930504d8f6a4132753c2991d4d45fe252917ea0a7157c82950c78bbe431a879c6b921e534ae2c48d2a817b018c05e53258ee24cea90bc4b3242d35062808d40972b2e5467e5123852a448a898c2532261318e3e18c62a1ef12ac87b509d894a4272850c63f214142ee25390baa1471f0c85150958a0e425282dc48d20b52e5e3e38b969bff193c6ff4e11856e3842838c5cb20e147de32291f68af7161c2bd442388464c9290dc46f2435451614a9144a15302248544f5f88463d7a7fec4cf1ff90e6e31f839a92670a4c4994fbf868a3efa02cc25300b139fe3958e7ea70b16dc9c1c17f0bf54df618a8753100d47d63a581df23e94dd62da8daca6e7024419a4c9d8e4632729b4cf3d260d4c4682b8884a56319043958eb30ce94aa68e288eaa3631ed42598b54977b11a41f942eb85d600b45de83e9905e38b439287f5164e4bbc2c08d5d0496093c51d87a50fb60fa410350d5905e3a2439a89d90fe6190c593824f049635ec8d887a49abb162c2c68b2716261fd41258c978f4a37b42474bbd85d62ef401692ef105e357464b8a3a9abb20bc5bb87b10fa9325e2c68b2716260a0c3fa879d1bda093c3bb827303fd2ef6175802d0f7a208c3ea49d9a4d21cd45ce447f90fa045a175c02d13b21f045de82ea83531f4c3e08d3d1c4e494c3b3847e816f12b427c86410e461eec33a80b703523572175d0d513b20bac0168da70a2637040248c97267e294264bc02d05d627646e090d51b4e144c0248c97267e291a64bc02d05d627646d385131b82012486a8c9719c74cfc51e4c97805a27646d38513146200b417589d91b4e144c6e090d52552289c2b78ce300924cfc5268747192d338e01689d91b4e144c6718a38a1ab2764175802d1b4e144c6e08a5919c63b2c51b8a63145a29ac2b79307127e2ebc51987472621338e4ec802d19c5335621d8672893f127c66a4ff5838e3fd2341c68305693b2e9588eca93b3276417590d5005a20d49a1d239251e012450f933f839a3fd4101c20704060a040f753218c4a4c842ab50d5a1aa2762765c6410e4619cc33a925f1d95435601690d4a63b20d4947c5250fb53b263d887af0aaa156c776925f16e71ce43394b6d906a1f524ecc2eb005a27645708aa5159e2ad42498b7316da2bbc9478c55152628dc52881cd1b8a01144b58207198b1e446254b7394d227664ec8b6d062d27666628b6d1d920bac01692a913b229d45388a810b6a2dcc5cc935a93b300b41758ec9198a2db44ec48f595362a5c5538a8305d20c442da8b7318aa4cfc4a887ab127e23dc45093831de611ec75788f493b34aa44ec8fbb1556124c144931ca553190439186730cea497c0e781c721713eee2b792a926862fa47dd87231e3a290a954c64125514d0e2b78be9128a3eec46c872320163e2a662cec916da0bac0168cc4a63b2b445b98acb125a2542662ccc514ea29c48f78a8114da4b861898c54998b28ec4ec8cc52563190439186730cea497c0e581c12171276654d8a97154e2a0c1868c55092227626c0c7bd1b013e4e0e38b549e134ae47db87089d930bac01683bb16da3c247c98ec914ea4ba4540916d94e216d48f789ef12e2315c4a9895112ae23646288bdf11fa45b467c84e10fc63ec4214839705de04fa764c02d05d62db47848f932562149c3ec87af0f621ecc86e8ec90216291c2b782e917d2251449f8fbb11b2227c391867306ae363c8e14ec99d921552958cb6d005a0bac784928b1f254aa62b78be91f770a247dd4f93944e149c3ec87af0f6643745204f0996da3c2453a92e914e22a046a393069e132db4175802d14764aa429380451b8a1f643d787b113b233143918f93193a19d41dc81cb07e61e1c3cc87051cfa425a662d05705d23eec3f09307237e15bc662849315a20c3431a88851e113eee4a2893f175e2dcc73d8fbb15d1276654d8a9726f615744ec52a994b24a2e5168a29147249b62b7931ca49b47e44104e918f7606a433a42eb85d63a443e0850b005a2e32748ce91154a29fc175802d156a2b64570883524722a4c14483c1892618b41e05239906a48de29087daa0e312b43e0850b09f241c44159014a2af0d8470141a191360a246c78885057a029c0d081df20fd44ee1c3847707d542d63d287a30e521dda748c2eb005a42d441a87db0a4a288a1e0ce91078142d6175802d106a1f6c2928a2f05d600b441a87db0a4a289c51888350fb6149428590d50faa1ec43d987bd210a15542ae934f12ca269c4f190b51451435641a87db0a4a2882764c55b1d4a10e486a90ad0b4d0bae1758b6d90521ef4436c02d0fa911fe3de84ad0a1e3e6c0b8817525c2156a183ca9d16ce2a82175c2eb1d9221b452f82eb10da29d45688acf15922b1c31682e915362aac249847f005a28b418387d888ff1ec42aa810b051248dc6c7430790da2b3c4c289c714062b1c54d8a7515922b4455590b5092618b4175802d0a4e2a243558b6d24ba33f4669847f0aaa154c0a38413060e377c247913b049617bc3e687a4a277) (q (ReplayFast.packedGroup 6 0x3472765c8fd1f613a26492882924a638cc06b4e738f7a249441492531c663b62505ca0b1475398636183169417314446c8a5909262de45058a5f14d627642da8a6919563e2c52b835714421b2c4b585271b8a01143d783f50f1e19ca719c5e51c530c9440e4e2390463a249349110998b1ef4492882924a6331486a85e51c4d386e80b8b829c231fcc92187f49b670c946d94cfb99f60a6c0958f769b6704a40d88db29c170c8c8ff8325002e4b926d9c0850bca355467b4d698a4e2ff26aac415046533ee3b88227264a1934671c4150e153316191921496f3027c5bc835f905e0d7c7ee4b7994162de2636c4130eb62c6c5b78082973f0a6c6f08f1f207e02fa5bcc9eb12da298c52d8a5914be2984534935514d52d1640187ff06161d147044b1b8c9a35a2578c6cf1b65282e04f88958f7a24944149253112a179475548959052249471383251d5518e6209935d03e518de0228f3080772a5c54f8a9d12322a0c18986ab2539008681e8013206e435400b801501ae454c495802100764d520cdc085025215542ad84391be23a942d382df02a6421c0538419003a08b2053c415045201fa04ec09d14aa029c41a86c3014a4a3c0248ce2814f0bac2e78a6f0b524bbc53c8a770c5a2a044f7897114e226cc53f80a514da4ccc68086ab11c231442bb8d6d17be254c7d19353100502963679238813b029404e88350d864d0a04ec0a5014e02749778ae0813b2a7c56982eb0b9e2b8c55784930ba2173481b8a0b131a273c2d4906920d615742bb85790e1a1c3c38d885b15ba4dbc0fe8081013a3d240cd40a7814a4bbc17585cf0b9a17442d480a7156e2ad4556915320d61c34387883515621d749488a42814f0bac2e780a70b5218dc3d4862d0c6a2b6456d8a07131241a48358311139a15dc2bc895117be22847578fcc8c6f029c17585cf0b523984215c83514722e7c94740a7a5de0bac2e885cd21aa173c55385a9154a4afc83588350eba1c349488a40814b0bac2e785cd0ba216a45318a591d5602943168635216631b453240a585d6173c5358a5b0b52398452c409f814e29f404f8a6715662bb405292e715be2a8c24983111aaa27344a88aa309262b7c1448a4f146a011499f8e1b15ad027e0538a6715be2acc215862b0c5a18d456b8ae5013e1cac75992b1253e19e204fcadf0c5a2b5c3158acd14fa2a8c575856f013e2fa42d48945005a23647c5835715e2293a215c0a714ce10ac5758605904a311c593849fa3362c6a215c0a7154629f4566856f17d225141448e6c862f1904766419b94f238cc95940a7814e298c97783170f7a20a46048a4a814f127c053819a813f18e431b862d0f4e0ba42b787e3128a252446c8c5111fa3e2c5f58ced26663be473785f9013e10ac71440a785d616a444a860525de029c3168b450d8618d43158b791e3a291c3618fbb14a12de6386872315ce41ac5744b4595b22b6c9988ac68c0b296430289d92165225641487bd1812225447ac8290f7a2e9244ac62d1491066e0cd8a6314f22abc54f8ac905d616a4977829115c1066e0cd849f94aa29c45378a7523de0bac9778a7f25d2288c24f8a81062631548b6449f8b521ef42f185e5105242dc9c8876704ce4e2c7398a6d1a0229da0cdc49f033521ce46b8bdf11d633ec99a42918ade124c5f4894512922364628888511fa2fac7c58ced1df20ce4148828f1c96210a431c8730185127e17585a9093e218c9778a6b14b6388c249931112a5218e2d48863112a1b3c70585270fb21ebc5288e1111ea0a249c38493110a21bc4a2895311aa345c40191c30e1a402c56d48f5a70e124c3298cdb15a215bc9a748959c22225455a8acf15de2a4c2498c54912b4e1c144939690c74a2c51b460594d6297c534856f24e1127e3de849f25de4e3451d449f90520bac2f285e30f7a302424f88290f7a30245bc8d80893f20a43de81a114a2291c2b7849f0eb2206c193826704da35c4386807d1df62a1224fca4d21c228fa0d0c8290f7a1b3c3ea419b94b22d1497780a785d614d40538a9d0d86066c32087231e3a29020cdc6c3154a00bc5138ff5148207bc70581cd03fe23d46f98cc50fb5029e55282e9154e0bac2d48a97139a25444508bdf12a625e454d89f70a6a3e8c3f0937b1de610cc431885b112a21f4174889b154e0c444dd89791536181414481a1014e0af424f819b20fd2d163de8829181229023c9c793168931b6636939b25561b0c765923515624e7c54752aba5562ab4545939f90064e765cc9332a7372b6c57486c31d9531b63918c6ca7330ac44a953978926221c47588af12a24ccc9cb4c738a4231ca636c8350d9e12346365397939a2a52948c281252139ce3618e73272b1e8c471c8e30f394e4e61487dea1ab004c00b90d4a72320a43b3881a9c17149c02286d51c1617cc0bb816d1b754e3e0098017002a24d286ac015129d3db632087232409276641786c321aa3db44ec538d905e30229c5c6cf0a4e25029c3c7dd261641a455b52918da21e720eac723105a1d6440f879b0e060754246925ea43b220c05341a18632068209fc025027d008e0478022a2a31f1c8a8427d8d5609f2826c64d209944d624a9134a263016489848338ed248743238fa5183a1f1440c85e9206609b438592050876304c85586a68bff20cc6238ca5224104fe2ff813e8277) (ReplayFast.packedGroup 6 0x266456e43658846291a010c0fd112a4bbc07391c5013e0a4c5c98021153e25e44fb8a9b153a2a9c48c8aa1154a16d466f870f1a4e254c4a885730aea24146848bdf123609f43f08fa3060e0b8c42f82a3116606e41b2866097271ef44148c08804303f444a92ef01ce00845698ae315ba2b844ccd30d239619fe387907a8043225497780e7092603f48e2809f052614d42118985138e280c5638ad115962b3c18987470e1e20047468951051a0a2c5ef891b0fbe1f848048fa30dd215742bb82e310be0fdc80e912310820cdc0104423892647146088cdd133215bc82888730fbe238447c8951128a251c77c890511b224745f58e1d1f1633b41ad80c101460a9c0dc865d0cfe286c574938505162104462842316ce1d243a5886a884710042118b929333124c4cc8aef239a276c5738c59248a3a3c71c895312a22364628891b1c3a1384374839508023c344624cdd9822124c8e28cdd191a15bc8594cdd8926266457791cd142e276c5738c591c721c4c388895312a2255c62888fd09c2392c860467f914e19fc66f4c11892647145638adb15b2477c2b7909919bd2ece5638cdd15b1232e146884088bb0a8416f40e781fa027c44a829325de0f8c07387bd19f633144148c5f0eb22c6c9298de50b5217947058013207a40dc8f88d01126a4e2c73943e38526193c114922b234a1d6c00a812905be2ecc7fb40e7912a4bbc07e809f052643843d7916d090200bc04f8895052603f497790e10f5e0f8c8b680e721fa12042d4812b065e004c9328f1f05b611942ae8059050a0b8c3cf92350d9e232c4c380c1182233b2073c4810b5204ac3da829302b2039c6f081791d7e0b8c7fb8d6b0182107c80e855d246a117461083911461120609587b51aee402c2ad43e3a1c21ed43d7889525de03f404f8293211a45b409583e3005e089c2ad840d213d0f8e04f8895052603f497790e10f5e45b409586d10fb219343da83e321fa0cbc0099265268a332c16d855d190e016420f84810b52340c171879f246a347410191851f76012406083bb19da117446a8b8701c639ba68ec7b50c560a840fb80bf07de037c2498e6f11c221cc465cae127122b621f1c09f112a0a4c07e92ef21c21ebc8b6812b0da21f6484687b5010e05640738feb242a14ac15182031ff203041dd848907c60b8c20f8727081a4cbc2ad855d0b52289c22ecd1d184233b401c845d11ae236447c894514724b24518875310ce232c23e8fb10fc62b3a870c89525de03f404f923923364384149922b23aa021c25a812b01ce485406480c11ff20a8c033840d05c6469c80e87450aba34745204c218926308291cc09f112a48ac14992ef211a466c25a812b23aa021c0738feb242a0a8c7fc80c102a20b8c393840d234e4c3c3a2855d1a3a48d654d8aa7154a34b462c4d1d99da235446c8baf128a34728eac12b065e004c93282db00b247527f5c12b096a0a4c04380e7242a0a845c78de11fd5485609584b5017e356c84340e7818a039c05f519b813e2254915829325de03f48b680210f6210548cd9215010e3af42498e7b0466157454d8aa51bc231641718d2ca4571d7411391a4a42b105444a92ef013e0a4c8cd80871d7a08cc2ae85a91bc20b8c7fb8d9308861d144bb838709c223846288bdf12a634763f18d1ca337005c19781f300ca4d12010c9390102020c010516d963631b449c8081004301fc01050e19a9a074c1278b8ea02f364c034500b881a3fda7f5c12b096a0a4c8968ccb0ab60b1c206935e9f77031407c80be81fb23d407e4e559812287a67bc5e519ed365639b8d949af7190414981c71ca9218603181cf16e91cfe7fb806902462d7207ec0fd112a3eec361809f0e7e3fd4870806710c21ebc3da86430fb214ac6bd8377091207347f58d031a960102430c7370ce6405c8058860a1c30a4c7fb8ff9054a073c22f8b5ca0171cdc80540fd912a1b0c04f8e231fea1cdc07e88610cf607345204861886e0dc4221886081fb027c44a8e230e6e1b0c7fa80fd202e19ec0e68a52a02f10dc1b88443203a24e207ec09f112a388c39b86c31fea1cfc149900b0c561ebc3ec896b01fa291c249901715c24c34859cc59213321cc4a8501789260c4c62c8c5512a249bc4398a9281fb1b0c0e6933f01fa0a9a805c4930ce610dc1b88443203a250c49e91f118ca31626bdcff90e6e0ddc6bd4fbb813e225439f82930c821b0c64e8e610e463d5c33a81c7039e3eec9a28ff700d2328c1978de100fe12d406490869f770ddc2068371088640744a7893d127224d4497849325c13a2636590dc9c470a4c7fb8ff9054a073c06780688e7f0a4c97b82f71c463a0c39f87eb24560a8a39fc2f71a762f9439f87410246427c5f88ddb04460cbc0bc8087196d3a0e320872b24562de633c81ab0ce9282e3de89251052494c7199152912b225452d49d98a9a0b7244aca6316f2027c505874513b222547418ad10f7a24944148b6324a6179406b4e838e8a1b0c3a38e8315961c8c64e86751eae1c0c38280d7048604a405391a7096a0a6c0cd8de102ee4c4a44ac09f112a3a227a4c8291bc93a2652c8b7914163a24535856f092616d484c86410d863bee6328c569d132de44ec8a689417282c4a98efb013e237456887bd1d113cc678f822c9df7027c44a8a0b12a6337c5354ecd9aba3f7268ecaef239a))) (q (q (ReplayFast.packedGroup 6 0x4c2421d879a8063008441a86c3006217342e8837d13d23b644cd8c6b1ef2099c1368c2b0f3a1ce484f4c6b9ad6048c22f884b0f0a01a42458c6b185535ae1498bf705c23fdc1318c2a9337174436188350fb61f54304899b1ef2099c3d149e99ad600824cdc7b30f5e165c6e8812316ea266c4f44dd18f661ec43d78f2105c2160c111855924be39221bec021006217442e688350d864a3c0248ed905020df46bbd1a304090df60108031106a1b0c94780490ba2173476c828118560df40918b6d0f660b84135820492331c8c3208f5680631b0c0108835123200c40448487065e35ac33285831dda212c6f682410496378c3ea46658c4a4c8c0c58555029a3742018c021123200c46b58d771db21994705c57f07c23bb2332c8351682368433281c7039e382a708cb4104460864705d209010136867fb82f509163eb26bbcd6b0d86165c41a8ed90fb61f543d787b10f663b24091884b16ea19cc4cd896324be0b642a9861322c935ae361931c8063008401886c3106a4a3c0248ed9050230ac1be8583024632da1bec2810d86212c0349291039639ac1004031906a3984391925f26c200c41be848b0c3e149499049198d8600842cb8835010e02140948ec90fa635ac48c87770b06184c425879a9ad739846688ce924be00c49004d5d98a22a8456e9333151d35565b98673087601a2688ceed22590f6609483d9241533a66688129199606c403f4cd1810a021c6aa49198252482c2aa930924be1ed466a43d98c4210d498441a9906216046748e1105f644442208b5b0c4a187c90585250315008601087c101b2177c41483d90351241e48c8a9e87d326244e58a0710b90a76020803d09fd036606c82eb0b52008414e92ef07d2241c3618c839daa287a483ccd10d9e012c4838a3f1906144c62b895711fa25445ef895311b229445238a410ade499c92c836102fa461c2624cd18f823b5468889071907289c62b895117be29445238c6d8ade390a1f4c29d25de008406c82eb0bc217742d487c1095a1b443ec8da90a1e012499f890718ae0fa44a88bdf13aa28da483ca811e462b8c5538ad1133a277c50d8a9515de3b3c56d43e9944e012499f8c5712a22f7c95a8953120a17bc10181b907d2241c6368ac70c5a35da636cc5712ae23f44a88bdf18d90fa65708ad90c5a334214ec02101b20bac2ee85a90f8235ac41783e91b060a7468e8d5c853b12b43fb87f319062c4c0a385590832006c00e8353053a36826b5cd6b147636a63688ed49ad729ac51b8a2d18ae25445ef834f260d0fa61f48d1d8da228ea06cc0d90d9e36a40104b2b8c8a40a2277c4ef05bd1a96256904109f2485c8fe44818f4a1e6c134828481b3120406c8a1e8903008406c8b2b0f820d7c28987d90d521b0c2408a511482292451f83611a3a2b2456e90d115fa1a9268eca49147e291c03e870f1499120614984ad19c22c6c2408987018a4ca2651c8011a163362595c0d914751ff62c68b1289e31f0422ec6d11a210e363878a6481b300843e086d11a2203621a7c56f144d036659586d100421f042568ca301b22b8c5538ad115de48b456d8a9500fa1c341a782930fb217bc76a8481163613c402489390ffa080c09582a1017d0d3e53580d98da2328c59580210f8212b468e82930fb23b543dd845d071a2ee40e481bf0e7e19440328353069e036415282e3146e35ac2d48ce71b831f8c3f093650e1e46e26b5c4ad24c2156a22ec049095a0a4c3dd85ef1636080c0dc8d6b090216a42ee85e109e2382c6e0894f08ba4352705c293125e117481b4dc18c5635da22ec12b017e089c22e4d7798ae254c4a88957120a2f7c47e8c6d158e2a24668c6ab170531b62b78cd10bf21c3423b91411db112061498b1b095a17bc3dd848118da020403f8f9a9ad7250c9ab812b09022f9c2f08c13207a0a041024d1d8042340e3688ed51441338614c8ec499bb075c1014ca3905e3b32608c56f0fbe2f16532870f14c12cae0108dc11655226625684f509f20fb444c4b2b80421b4476a8049267e28824eccf9914c92666365933e92fb08b416e494b8ab641542aa48b3a36e338244ccf170ab5076612881d8912b12b427a83ed0aa521ee129830888474644708436593b24a6a10bc3710ce5068e6a682d881cb1aac617409b8ade16d44018b2b19d901ce04d8dac8043027c0108a0b00422aac5578a97156e01cc55892af01ca2ad40d18aad178a43420d1c02101ca2ad49858ab700e62ac4557809f112a0a4c1898f9912a22f7c3f182e31486039e0e682a281cb4bbc44a407380422adc44a809f25de4c2c55a80e706262abc556862d152e1b6455589bf13f625f414982b700e6334483d8945127e16ec2dc889b175e20043a9886b10f603f418987ab09322d2c07282b481fb236444284bd051a0a2c7b740738c5a1c6438d80fd12a6254446c8bdf12de1f8c80482e310be216c15282a3112203040dc8073098622141ad8f0c80e721ec44d83130f56125c42081dd056a068c10b807301c903f6189880117f20c8462b875326822c0403b894b107e2264429818105e24dca073c021013e225497786410d863274730872307c648ac430867522a6039c7f5801e81cf0dc46519344804300845208021013e039c3de89251052494c71991ba81cf008407e889525de039c04f82930a6a29441b28ad315c6) (ReplayFast.packedGroup 6 0x4c042ab44678f764cdc5ac87330ff10e366298cde870b2a745568adb237a3b4a175c6a31cd61a720d4c46d08d21a720d1c557196e10dc66a400f834600843de882b180600840d185cf05d606a43de882b10321d140078325064641c41c28cc524a6317c505938f23fe005c3768013206e40f482f8936870b00840d185cf05d61ef4007882b071a494c1c2438d834600842e782eb001e0c9419187bd105620645be8ed908da119c7059320813b156c09582d3013a1eea1c2c32506463aaa12ec6d51e5d078641a86d1251d068e01080310f822f6a018c021014a00c20cac247171d061631a86ea81cb13bc5c78299010103763218645010102763218645010500ee14d8c348063008404e80210b2e20d401880e501ba02140d1829300761d74137827504d2471416c82e31fee122c2bf86650b520614354861c830b20d494787a514a61c341c2825c8077008441a803101ca068c06e82570b2e0614185826704da065435481e1071a122c3c68ff7213e08d493c81b914a2294c8e28a49147e00ec5c1890112122cfc5d78b87176a22fc4a3880314862fe424985c720123be45f5808d06ba21721c6c0210b2e03740d1803101ca20d40c2826d04ce06540f086a922ca1c3412e838d0b52294c5248a3f00760d842a5c2b119dd0e3614982c909de0a8c1288eed0c3e1894292932285933fdc16480590876155a12ecaef248a24d20f0d22b07c609743268ff7171e02020cacdcd0f3a152c84f418581120edc010838d05c63fdc24581950b5207843548185238a187630e8797154e2a5456d915715d11e5e5248a3f00760d845218c571c0635744a9461d956a2a945708aef1526491437841e180420e347fb848b052620d494781e0871b0a4c1c682d883c3294c04483b7004220d43d1879b04c6078416c82e314a20e1651f803b070a185e63e8a48870b29241b08e03146508164018bf50fc107ae3d987af044e30ca0c2c22704ba07845c292ff025606120f0c7271bbe0e14091919f0309068e0728a3a832b021441a86651dda086413f87a104ee01646de81ea830b38244bb808081bb039401880210b2e20d4102819501ba0a4c0c2878303c20cbc332857f1fee068c7fc41e18ef206ac3c1808703c20edc3bb816b07c609744bb8f451fee01fc8898eec830b008401880e501ba08140ca86a9030a122c2438617065e004c00b801522a64e3c81b9161268a0c4c92a89368c2f3fdc149812905be0e366a682a2830b0a4c41a8185071a0cbc1ec86650f4215fc776854b84a23fe21c6c293106a021c1c6816b1e8a189c2bf85831dda14946998ff90386487a1c6c12905260f645fb8f1f05c21e8417a8eed16be482a0c2c3e304ba185c7fb93450f424d841978285222601fa06ec0210b2e03941028195106a06141c687830ef20cbc043816b0eee3d143138cd10b063bb429287cf01ba152c670908700fd0e360c2802101ca081441a832f02d60e343138525143d0e3607280310042165c102819514a229ac0c2832f02520c2c354848b0f1a0e342ae8eed0c3a28fc01d8a4906c247a4531895313b1187652882210e0a1edc16f82e314b2295c53083610fc625148448a5a871b04a45a0920b2612155405387b50e09061601085970062039410281950d5220d40c2878303c219942ae8a5114d646ec3ad8a3f007629241b091e312122ed467c8a42830b00842cb803101ca08140ca883514a206144978285049a1e5c1258241187a199430e838d149106160728129030a0a14125824105b924be010892f090e3aaa497c021040a20d43d0870d0c3a199633285250c3d18762ae92fc8c2f3d446ef418581ca00842cb82051996065441a812919d224bc078817b030a3c843eb861d0c2e48943d0843b261124be0108129106a14940c391170afe3fb43eb42058b9a17448dd419581ca00842cb8835125e1f6c3ea87b10f6606541978087025215542ad8eed0c26456c85a87770dfe092c16f41958f660f640ca81e12376121c6f682050cc924d655a8aa515c22b648318a92925f4c7401043d9850a090412582d8840b3bb402c928c83c3021c6748776832b456c6e6848706fa04a48dd40e5804220d4368928f009203942d485cd0ba2065414087db040a182413987a2832b454c9c790d5206e4584189939e81cb008441a86d1251e01242cb80e5010a0a040ca8205040e468c0f081c9199602047769208832b03941408085004220d4368928f009235dc0728021106a1b4494780490b2e06543ea41af9c2247b42aa419585021b443d981af252237341be812300d221ec0ca437d8f623fb42aa41af810a02241378e6b05c20b64935820081cb008441a86d1251e165c01881af052630243d887db06fa0cbc6658bb9039206fc77692091256007c4a78935125e3684316849301c90df604381290aaa3bb43098283216906be01088350da24a3c024859706fa0cbc76c84870cca160c77682831bda091c128887b040206bc16c437d8da2008441a808702520df40b589e90eee0f6463586250f361e8c1268eec98d7122c309930887b304a43688597106a0f643e985831dda1ecc141879d048e21ec16f49e9804204a404388350da227a43d8855520260a0c85a8c2b8c261f6a4f4c021133720d4604437d8252021c41a86d1251e165c6658ce901e21ddc0bd81851e421f4c30b861d244a)) (q (ReplayFast.packedGroup 6 0x35c439490ef0cce1344485c51f143d199e77786670e1521b63de92530f7a2ed4739890b0f7a3b642f2886c97731ef45b1881b0bca0c9a485c7bd12162ed628f87d69217242c89387bd0ece4e44133939517671b4450f490b894e15f496f85cf249115ee485857a973f129c96b8f62970b178c60d467f8d6e19fa5b6c60b0352156a5afc29716d11db63b68fd495d30ec417549d983520d2c175497d8eda1c2a49ec55b0aa60524864492f801e1efc01f892f105238ca49bc129064a1794042808719ee0f4425982930aaa2ed4752897c925f00fc00787bf0d6e20a449292530cff1d7c87a461d803a00541d887751c0118263ba8081074226e21d5ce4f03190d7e19190a284031dcc1d5869c807f003c01f82010c92192c323835f025205e42a744ed80b21e7a1afc92f06be003c35b82010c8e192c3db803f0b521efc33f812b0c3a02243b1802f09da1684609860889db13b43ec467f8c7e192c3248f15127a24e44a7892b128615bc33f492f801e23be3df86b716d91a6e98286ee8ccb2c9c6f8461d865e0f42304c26b0075153e042807f05360f421c6cb7100290c1e69687fe8593353416f4201807e16a400787bf0d6e0d7c3058201003a0a645b880150ba2178409481791bc20b840d8866505c608240d381ad0e8a1a8c1c383b1059212442a78ff71b2a0c1c1c68ae91a622bba2a7ca6b060f1ffc4a88bdf13d237043f0870d1cc90b26007885d1be22d946724201801e1efc01f86b70c160d7c2d48b5910ba08043ab8d7d0346469c09182c90a9e264c20a8ebd0e0615743868a6b18ae25445ef87df14d10b2658282c921e9080600787bf0d6e2d6442e835f007e080404285d10252153c4c9830706963af47528df1045a017a183c00f007e0804094817906be1efc35b8b5910ba153c2e8860b0b521a7449787450ab20fdc7318bb314d61ffc4a88bdf123629a41838c1114bd08063df86b70c162c14100899300263dac01d42018f7e1adc305801b002e18243b18265106a08043d1460b88de11cc34e46098be645ac175454f82ee05e45cf43d19e620b82164c76d044e1c2c01d84150081099613482650d3d0806304860d0fa50766903895111b900fe00787bf0d6e2db401f41a384421ca4382403f801e1efc35b835f007e1ed43258647003e04ac5a0819b0ab63a9404484051709007e3da8731003d066e095854f168100fe00786b7007e1efc4ec8b71239e076400787bf0d6e27645b88299003a0d7c01f830b160a04a40cd84ad0402182c1d8861d034623bc7fb82f30592122414283d10d361e7a1e8c2e30f7e1a7c3a283d112f628e2477c29905be069c15141a39b2a068c0e385a702a6458a30ec019037e24da305c2990d6e1efc34e88ef0d461d140d281ad05be0b8c17a8b7514a60f46400895117be3704528420193b200fc1af8299001e1efc35b8b05033612b4248812903b200741858bb505be08240d381ad0d461a7c1c383b10e8a08041e88a6b148e20044a88bdf14d627a4608861c87a3007435b8d951dbe1dec5af42018d6e1efc34f87450d460e1c1008a6b071a200453289e912a21c3c317860a84031adc3df869f0d4636546408edf07a21dfc1004bb59be232dc5b2c0651bdd07664ec829906be003c35b803f06161efc1f18757045237fc5b2869f0e0a048c0f1870d0e460b7c0ec82e3095a29ac534820514be16d452d438d871a2b1a4ecc00f0d6e1efc5ac89d90ec206a434e855b0756422a4ecc35f007e003c3df86b7160a05d409489d9061621740cd925b0ab61554143829b0aba01fc1a5869d17961d1452c8bb314d6200452d8a6112a6254424988851ea64a925d9c6b70f7e19cc3bd87d493b30d7c00786b713b2476c31c49d9801e1efc4ec8b04970b169c1168155171d2d96209876b16dd205610e82de8a9f205469941d98532003c42e819b002a153c0ec8fa696bf1efc3ea419b801e21740cd4b59896612d44c949d98252334403f84b513b12c161758c1316ca1a7a4ecc00f10ba1efc2aa855b1be210e420a85a71326054c14d84ef210d1bb63749305100100fe00787bf0d6e0d7c665803f095a1cc463386ed0532472201fc35f1996003c35b87bf003e276404380890ec2265c63b869d0756020c78082991c12078c0d68dbd05c2048c17183870d6e0f646a7870d109621ec5b4849114a627a46e08945127e23645d78a0b007e03041534a0b952e316454d403f807e12fc260836124dd27a68e68acf19d62ad201fcbb31559007e324864b0c7e3c5449c893d129e00fc00f8041128624ac2b785b50b421d1469349d986be332c00786b70f7e1bb400e829916e2199400a875702523c7c16d82e1034e06b435183b113b201940aa8cb693b30c2449bcaf117711bb61af8ccb001e1adc3df86ed132612cc49b892f069608cc2ad876302461a7c2d38265088e10fc3cf4993807e010435149378aa6155409482eb126b0d2c02046ed999633a437687571bbe40cc4c9812324622f0a497c35f1d4a003c35b87bf0d461a7401f87631cd612cc116812910ba4792484c3ab160921761498b688f2f005c00a829c8e631924325829c8ddb332c6748fa7002e005402091692585199634f81e7035a43a487a43658b164444593858d161e08841b2438d955a0e3456d461d952e2a6c553838d8b6a0e32233c4670f7246cc398840d0ff2) (ReplayFast.packedGroup 6 0x66e11a87c510da04b405a819b0ada40920cdc2350f8a21b414e8aeb016a2b7c5728a91025a016c111855d21de16140cd8ad70d56299c68c8293128a406c4829019142245ec0dc88990996458a111c7c5016a129c2a98555112a0fb41114235816a21b414e805b071e1a3c22c858921de08d4276884b10c2073c33d87b726320a9a276c55d15d62a4456f8ab315ca2b3450989d709da2b5a22cc12d10da129c2a9855523a634c421b8eef176e0f3c043846108b20c9c7b3468f90da299a1c7c86d016a0a7402d8ab315d62b7c5668ae51522284c4eb812d071e1574877823514ce13b456b886120da439a276c3910d5634644a28949120a342447e8a1104fa30949c2874b0e9242444458b00871f21b405a805b025a129c2a9855502460e3c67a429d825a2094944419b894e330c595819b053a190c1b98b7289a70a0c0e48206833704ac0cd92f90ab611843cf824104962e3a22cc7af0f66218486e8069050a04843cf867124790e3e2538eef24c646d442581c58c8a071433a422389fe141c78b419584fe34b2096c5cf0bc604b42c2848f21de16242ae8d0510da02d42ef85e500b646ac5488ab315ca2bac56f876704fe06541c88635272a1e7c53e82e9101e1c3442582470fca2b5c13b89450d5627f20cac5cf0bc61d9c19184ec825b04b468285cf0bca178c2ef80b510da129c02d91ab15d629f4174838f044646641b9837b0216123c0ca870d22e90e3e56f8a9115ae299c35591d306ae43ea0cac7670f361e7c405827f00d2048406e8e91010104b668285cf0bca178c2ef85a9016a21b4253853523560c8c0ca85e510da178c8d580b500b6173c2ef84a7025a2cac1118e6306e640740404223894e3d8c268853101a2031c42590e70ce506565758ae515ae33bc5338a9115be1aac55983910c6a284c4ca829323a611641ab88e1121a4184772902b09cd04b6408880b0f661ebc2e785e3094e391c3cd87371096048c5cf85e3024605442ac84ef186a106205bc299002a088c8ff82d8816b1f0c09685df016a462c0ca8b95071e134c35786d7099202da1c7c12d016a20cc32384a710ae20b42ef918b032a2e543b487c325460e3c2c490ef0b0a377c24787051ce24814120829d22a21e7c0b586bb212a287a1c7c38f2315134e8c586470f86129c5868555071e05c43368b04832b1da432385df06be1e545a39150816b04b42ef87c3094e02d431f875f0d5e0f9c6338cd5160902d609685df094e1d7c1f380b5010a335435d89d8816b04b42ef81950ebe0f9c269920f0b0a43bc05a87c310da129c57491511826123c4ae868f04ce1924398879f129602bc1288ea925aa293a574c5df0f86332a347c58512ba19243478419218d25761f38c130b12177c3e184a70d4e0eb44a58d672035134e0ca812d0ebe0f9c2ef84a70aa63bbc1c74195825a1d7c43685df0f86129c1af8b4722a20ebc27f84f50a0e257478b80ef2506006499681948467049c4a540b58bbe1f0c25392ad1782350405a816f075e0eb45b58041170a47fc1f3412d894e134c096857d0b9e2f045868cfd231605c41d88c131f6504b626987690c8e08cc3e184a7025a462c40c8b9510ae0ec47d9869d182609c435d878b02e21c14941821f03d104b626987690c8e08cc3e1886d0bc61794675898f1fae33dc0968ae899ef1da43238cf7082a0ec47d98c1304d63e943c5870499ef191c4be89c504da3e92269c75f19ee134c11984a719aa1f0c4108ccb1aba19245824d5d8f8620841938ccb04e20ec42d04cd58f86021c66a4d4f9a66408c03f4d338c92192c03f466d8cda06aa698c4a70aa602240428bb7226527663e1808702e2252c2ad801d0c920d2c7b444d38ebe21b42f285e319ee43d46628a4e825b012c253801b0c9227644dc92bd0ab20d0c269812d23424b3c2984cf790da4cb2662c7c30eea079434f8cc50b4133ae3e185e30bca40ca119c86d265a08ca484c6491212005a119c7c3094e33ac67b8eef0466178c2f2838d248e1d7c17590f513724064040812b217533de31f8373165634c43dd423386be4a8c7778201046533ae3e184a719d60d7c3af8821064a43d41008d330aa62d0467b4d33a1ea129c8778db1032b020c095855b08c211a42d081e905061e7c129819484031f0c324820099ef1f0c67b4d318536264a67bc1a90c963e42675c7c310da178c2f285cf0ebe33ac87a880f09da33da696c48f0f3d33de2538cf499df2b9456b870f15d513b687785850a92086413f848f09da0b72436d12710d92e168628419129601948234ae98bc61794574486d90da1ef467788290d6e1d7c5c2894098fb07942d04b85970a206440d85e5064e09c463e8b0499df21b43de882924a61adc3af8e3319d7362c87a4ce58526458c179824305bd335641081711296156c1a589b899971dcc9264cc58c920ec265bc7bd1052249a63ec5a10c92486a635c75f16c52fae5f5900690db20a44364c53894e3baa61ac5e30bca005a619c51f1be5306e25385e30ede104c3ca855b0c9a422a608c013002e00aa5f5c18d0296053c26a4bdba3f20c9c60990389797031c26b4af38a3e129c80280d31d16147c57981ab0fb12ee628d8bfc8ccf3bbc333870690db1ef460487bd10da317c2f29253177224948dd4bb990da317c2e79127141a1ef43ac881b24a6129c5dc826d04ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x224323888f140a33da148c76700b60a42172c27701160b940168767052320941488f5b04ce1e743fe8b7685cb022c19182918ece209440f42778116358a0f3cdbf149d075e172883e831b006c32486a7024f12cc1a5904a816f18fc88d408b816a178c2f2808b016e19fc00740dd8d6218fc17540b799fe022e04580b70f7a4e4405a800f0c8e1ef43b885e50bc6177c138826d160a3ecc38586bd20cd02de05a85df016e022c67d809e816f02d42ef808b19f616a43e180dd159a2acc5518a7d15d6124c2b78be9016e24fa06ec771104a1e4a05bcb871566191c270838721fe293a045c5e3016a1d9c045800f0f7a4e4441486b704e2099c5eb85a1272a0f4c642408b8bbe02d4045809f031a0eec2ef808b00b602d412b85a9024e275c5098ae5159a2acc56f8aa315d615bc2498a67016e2b5c86889451292236462888fd1c3a3b4c2fc9385072e2c4205bc2770bca178c06e8d9510c202dc39f418d94ce181404585df04ae16a40c6899513ae2b345598adf15222bac2b7933311c231445ef88fb0fc64e14177813a831b02d455141278646049c883408b8ece17942f187c3011606340f38a6681171f0c05a85df0b52022c30281d7141a2dc4304827715ae2a8c5728acd15662bac53e862f052109de3b38323025600ec5fb82631fee12243cf8059087640720ebc5e30bbe0f7c527412d959a2a445758cef06c22e9c572408b831a283451d87c316e20a040f2812d0ece022c0eb827704a2203c3ce418d8f86177c2f285e30c3a48c41ef8a1f0096177c05a85290bca178c803818d0286052c032814f228615649b689bc87bf1aec66241e78c7e428435981e705d648c41d0918884471b0463e4127964e15245ab40bd95922a6c5449333155502d605a80bd0b9e20b498f40bd885e43bc09387590b12377c738936b017a0f7c05a934b1a0a129c347822312ba01fc87c8297019a02fc0ba88210f5e3a543828fb71a3d088e34780b5024e1d644368a0d085e43bc2c48ddf044639c49b580bd269634146d9845916d6304402084cf09960fc21ebc3d7040d2576093886d016a283405e842f0eb243bc2c48ddf2356088e2428413044522263e1864718ed10be253812707be1d6431180bd161a02d42178cb31db110be2538127161a02f41ef87590c463aaa05ec3df10da02d4506812726961d6468284a7010a33ec217858921de377c444936b017a09fc9b787af0f6e15343cf808112ba299c06680bf21b203ca4aec5031a8a13e41e59210885f0f7c0938cfd010a10bc05a488f810a02243e1918b0c8e2c121efc86d19fe049c1ef90ef0a8e02f2444cddf24751e463c882630e090f7e1ef85e5024e02d41b5842f92ba43dc695888901010f7e436812707be43bc2a380bd19fd0f7e4368a35016a129c81842ed80362842093c86d146a10bc3478ae90b0a27642678b6b0992129c09383cf0ece1d942ad90c5111e267a093c42f0d1e2ba48778585016a27642678b6b10da2834093848523f220843d98899254e1e7a093c42f0d1e2ba48778585016a27641b584cf16d621b450684a712960f7c042925b19aa049c0b3807f1042286414a81c3238e0bb415443df894e0dac5c2894b099e16148778589031a359c5e68fc1113209fc1ef879e96d70a4c7fb82a495d31a3c25380b519662572508c233179927f63ca855a885f21b451a89fd0d1e0a5c68280b50bc6179400984a7196610bc86c4a0d8d72016a4fec86d19fe02d44ec837506d61a3c2f285e30bbe21b43b38081052a02dc98c89fd0b1243bc13f889903561e7c79b89bd07be3f0451a49fd8bc6179405a837506d6020405b9319052a46647de82a4885f0c8c21749d98d1e02d4971895d90da28d249ed2d32505226602c90e288b311646d98012912b021c209904a91170ee41f548578d6618fc5b9479588d20d2c4a54733838e3f9a2b6c63f1ba502de7fb80b6885f0a4c824429d836a1eea0cdc42f085217e20cacae70c5e2b62096c6c103fd02d605a812d0eb20a740cd886d094e15f45e08f73105a2c3467e86231032429c8d587af25461c8c7c040b5825a1d6405a819b053a00b40ca86410e46327472387050cea1e7c1318fb6832b21b4096819b0eb20a7405a802d032a1e54533419590da04b40cd8759053a02d4016856d0b1243bc2c28ddf032a1ccc5334195832a46aa2b6c12d033615b414ec19b025a21b48978cfb08b20a74408cdb32355202e0d1912e8f2b129c04386230b1243bc2c28ddf1ce2123c3cf82410496092458c8d1f00fd1cce73884a70112104c49e80830e0e37e406680bb9f6e02ea311ccfd0aa61554206811d1bbe43e22b6c4a719fa4a8c89944ed839e399a24ec64116e511663b7841316de306a1c7caab04fa2b1a14ec5870e663c6a0cdc86d025a178c2e78759016a016c67f8adf08b2127453e8d0515d60a742ef85e5094e299c8e98357071e07f49b7893b03361904506880b1349066e777837f0e0e10f40cd445995221aac5278ad7050219043918e470f3d0e3e386872324262b5c59f862d0cb50a762c490ef0b0a151c6ef848f04471c1c120879e8337098c3cf412d894e04b40cd857d0aa62f04436882d04460a742438bb7214e1d9c44786230a3228d214ecbc10252129c2be8553105a088c245848708323bfc11ac3232085088e4168bc10afa477431285192645) (q (ReplayFast.packedGroup 6 0x1c5c42f456d9dda154c347855486fb00ec2e78325025238cc1be87b10afe1552233c03b0b9e2eea148c03b0b9e0f1c40e858102e248045ad93088273224c4628138846b00ec2e783b308ce14a405a8291046a2a8c5728ab315be29f42498635051221bc442893f11461d9c7ad881f06161792294cdd904ea34f2148c29115d5119e3e1877510310a4601d85cf052108d61d9803b0b9e08d21e3c7b10076173c2c08b76876720b401d412d8c7e462205bc62f1e79022e362848e8077022c01d80b5013f31ac007409d86960ec201dc03b0116027c09680b7013a0f1c8d583b3115605d429443c78f8a12b405a80871f061dbc2098be7161a22540908ea50b4e348485843b3816e46ac1e3812d013a00ec3e284ad01161d64311846724fa0ecc02e8a34878f04b456680b51546027c575856f013a29f401d87c5095a02dc045853523161da432383af074e0c2c819815917d20ba43118289128a24fc75288d9113e492c15f82bd026608243828723046e131405081171c76030a096c09d0076022c2b6803b016e46ac09688ab01d628d2096c09d14fa0a2401d808b159a02d4551809f15d615bc2568be905d20c3449f889f057e042c4fe409f81160f1c01d87c501162d4401d87c5016e022c8d581e716a5027605b85b3025a027464e8810813b04b42d9803b013a027a096c5b300761f1405b812d10221dbc2098be71f062dbc091812b05aa181449d412d95ae2b3405a8aa30b662bac2b7803b0f8a12b405b808b19de027c0438665025a2b7c4ee8a91035e433400c85b6825b022c05b803b016a2a8c2d987c515ae027c3328087095a410448485b70032192c8668c670d5204b2332cad70cca0e8c56f8a910d5604b204fc03b095a02dc04580b5013e46aa2d9c03b0f8a02dc04588250b65199625683af075a46ac30ec1291295103e39c879e87cf2f7c4ea8a68813b0f9c3e284ad01160274595840f0b6d0c7631f831c8c0b377c58c43e78eca0f9a2dbc0b7011602d40418b411d4a08b46a58665171d15b67f891f907cd14a63ac83e68847078c631405d81d601720f3c4ad02ea05c44fe88aa8163004c3cb409f825224dc00e894a8077022c05a80b10076027c3e18769103214a4058803b011602d404f918b172a1da43e188190c8e29f45598aa3159a02dc8d5817502d60f1c575856f08462fa434e8945076228d446c8ced0182079a294c4130c8e09ec74f89c51cfa1a7a115c4130f5e1ec474f870b112a006411544238c8e1da435c86bb0f160ec43828fb306cb06b40f4403b816202dc04580b5007620443b7841316de476c920855b1d4a048c09580690a5224ea01dc42306ca46ac668832500761812294c64d1b25119e3ac882086cb108c3b78529103100ee09481b106ca01fc37e803a86cb0d9423344238f621ecc2119337101a3772294c41316de476c92093370fd6088438342ad834a07ba058c0b5055a2a8c04580b701622b34559856d11c22b7c1cb8ae5013e243447c8aeb0ade284c4eb89950a6a299c29486530c3a251446c8cf906ae016c33f88610ce619dc39b85b68cff02d43da86a521cd187631a856f0fc61f7c804867f05de1c548fa81df0e9620fc346891707221ab2294cae50c6a2bac249856f13ae265456b852921a21d2c4a2894711b203f448e8cf9118a3d7c5b342ad811602d40588acd15662bac5728aa30ade1a9c18582ad14fa0ba45f48945127e236444f8ced13ae265414482bf057a18ec09a80a10422210a156ca67011602c435380b515662b345518aeb0ade02dc2b688e115ca124c19291ab0c3a2b5c868862f128a24fc4378a35149e236415686bb19f213941ab8237070e1214849461d8ebe1f0c30e46a78f863dea2b6caeb016a2a8c2b788d717be33b467c87e30fbe2fa4060835714ce0b8c3868cef14fa0a4c15486a7038e073c8d591db1a9615b4873805b0ce51a9e094832505b51a9632293668d1f048c422467f8fc61f7c9c282ef141118763579115040218fc3e180b51b6e2d540e38b5884ef090c11640b184ee02d4058809e8b6738cc8fd4397872e16ca302c129064a20843d8837d0b1615522f1c039006a3e244df45b38b663b4a22cc64b03c6265a11bca9106c22b5a0c6ca9b160e2b1a05bc08b016a02dc007877516c503e62f18a74816f02d422c8aa3159a2bac2b7808b016e33c48b8832314fa2fa449f889f05d209d45598d3d061612b450989d7132a021414482bf021628d42aa80f9172a18147b68c87005a2b7c56b8a4f046e2a4428880450d4a0fd43c7936e81f312b42ad832304e209d4042808912961e540c688ab09ea00b407c8bdb149d06be00d81ae8c132f7c45085e48c0b191c447878b240917961748e768bc72b3c5658ac70e1e45d22efc63f1aad1166045829085cb072415442919ac60a420d7c39f219902de12b808b016a137417280b7159a2b7c04f8aa319f60c8c3b3805b10421ebc3d8852908b219d40d786731d4a299c22185b7838e1cfa294caeb15ca18d4249856f1426275c4ca8ad719de43448288945051a0a2c62880fd07be21ac728902c88b3212c39b812306f906be04481af0aa6048c5db8d54885f2dd40e5806887bf16dc7ac40b7816a0b9426e80850112022c3e190a306be1dd4138818d016e0f7c5668aa314fa2b9456b8aeb19de124c317856f20b10f7e8518271010a) (ReplayFast.packedGroup 6 0x47341c38894911f1ed425984b51326078c71b40b78f7e1adc09387d90c12147c03d88ef23720cf4352892f25d20a245c9888f15a22114493891726ca02dc4ea4927a5d20ba4352855d124e41ac3f085a9128a33f4442862f26c9249e386870f03fa2b2a447c12717260cf43df86b70fb2182428f88ef0d4a24bc9748793261601ec2ae856f154e282c17485b512a208145ef870d12762752304c6b711de049c19e8a2d124e1824447892f0d49223e3df8bb90cc60124839855d146e158c5159209168224c2304c9270d6e1efc477812717260cf45168793111e2ee4304804920e5182619e8b93147228a451b8a231f9631642b1828912a2182451549279ab623bc0938b93145a28e42d48c5711de2e4c2f585a90f7e1adc19e855d00f625445ef8a2f146e15bc5138bb9094e0124839892714460ba48358ccf0e1a28cc49dc1fd122d249e2f584a705262da43248c411391049e0938ef48ccb2ac438786649217192449341279216049a49bc563126e2b1249ccad1159e24de1898204924f0d0c7a7412791de049c24fc55d005a20a424f86a4824f1adc6418126922f1adc3df8d7d0c8e17bc5af804091573b5451b48959afa065466d488f869e28da421ca9b031a12f2093c8ef00f6210c4978e1505921a940938aab15a228b454d897b18ae06348448952824f210c497807b059223bc35286011c2a049c5568a9714522adc4bd8c57150a396c4a9412780f6210c49788ef1c2a0b245298c59143e255c47e895117be254c62888d911de1a9403d86010d6e1efc4bd804b09c613842fd80df070e05f46be80ff018229140938aa510db2a7468c8aa085930a4c4178fdd05ee1fd4589927302920b22421c33d175a210c4bd8a2710da28e45118a2924da28da436c8ef148d211655584931535210e477807b0d6e1efc19e884315a22bbc553856f1019210e40a8a470f2616d460f895312a231445ef84e1070e35f44ea819519b629fa40acab5155a4b1c54b8a851af246fa408c5b5183e2e64769480d813e2a048e18c2917d11e5e73d802d0c011e5618582d90f2518064068601152d1e4e1898f2287bf3234577439b95762b0c3878abe824f3df426080b995260d8456c407b80f61adc7fa407b80f602e41d6807b01720d0c0938ef4817318fc35b87bf063a1e5405c41278f2e20d43df86b700f60f7c1cd852b105220bc00d863f1a7e19cc05c804b0e1a212c39b877b019e388c2ef81e9010a00bc07a80ff02fa049c3528e150f2617ec47c88f717be2ebc62b8aef1a2e2a02406c6011b350f7e1b683a11a7e02e21cdc797106a20a403d863f0d6e21841cd8373095201a433989a924320f7c3bd85050a3e385471a838718ae254c6288a2909c2126c51547978f7e249a03dc7bf0d6e01ec3ea43cd84ca321205cc63f017101ee35b863f0f7e264c14b8e8900f602e67a6831c80f720d441786b70c7e1efc4c989a5052e1eec25a8797105202e405984911d120e1c03d83cd12f60eac6cb43cd8d4a385431f8a2714723bec4f4407b8d6e18fc3df8993052e1e5c7448087010a0ec40f487bf0c7e1adc34f877b0ce60f3403d47fd81120a1206ec7bf063a1d8406e47978d6e18fc3df899309622d7a3cacc090ef63c723c9c3431a7e291a3bacf1f207e0b6a39fc5051b4d1ac635890c281df13bc19740ad8a0a02b407786bc8d930a6440a46bd8a0a12943e08f0f180903be28284a501de1ac60438177187644a2077d0c301de135400d859906fd02b625287c109ae45bc056801b180a4bc427d46ad8a3e12ac5e546a79fc62a8a352cdcf15862b3c2af8aa48c7b18f4475468f8f7e1afc3ea467f870e3f3a332d17514e1188e0bb85ec8c0b1edc3dc83548be72a9455a8ac30abe30fa2f6c5ed005a17ca2e7c6010b9e12fa300c49509262aa22f2c01d037e3fd4634801501ea0e8c81d45cf9b9e157c5614483803603d21efc0d507be146c1bc8c751352071c2e743df87be120c51c45cf895212ac49c43df8f5e1ecc74483df0b6f1b2428d8e9a87bf0f7c51c448398660f7e025810981aa147c875810887930f6c339808904d20f243cd43db8ce637b43d283c987b6391a1e3c4951589008e46d88d7117a23e41e480230c0102c627c80eb01610ece7b8800e867b1efc664429198ae2fd4983422b8c821cbc33c81cf038e42e421c806883cf18fc6f441d59cf60f7c55b40b585160cf204fcaa725a22b6a01dc237154500b605a803b0b9e027c01d85cf03ce00b4044876f052208ac7ba402d816a2a8c0f3803b0b9e0ecc2338adf09062acc2db87af0f620f1c2f28a7d005a0a243ac81d50ada207c56b9013078246ac54882671b3116de1d9803b0b9e16dc0f345e583ce33ec40845b78eb220622b6c72913461e72294c1cf0ce9120e01d85cf095a1f146ec8529016205d40b88c0b1156156c28483ec88cf1f0c658437d890636d2148c4130ede00ec2e78b6f23b634442ad936b211508d635a8f1c83cf00ec2e781e707661d9440f91f9149e0ecc0f392530eca00ec24387b10ada1ecc14187a104a2094c1518a6683cf08d401d85cf23560ecc14881e71bb10a4611a91ab07660df453e8289052202d45518ab309262b942338adf0c6a22144a288a315d6299c01d85cf005a0c345278a35030e31e454883c115ae07348d885e488cf0ecc233456d8076173c2b645b38e2a))) (q (ReplayFast.packedGroup 6 0x30243e0820322a606e470d902090eb1a3c0074873802a005c0098041005603743618eab267e46ea436c50510d92176290885c90e31f04436c4a51ac921a62db897290bb1b3c63745918b22135241dc0630442433a008cacf146e21744a98c51107621a48e68011131521a66d48a690096201242ecacf15de18545618a3710ba1f045798a6890bb2b3c5778c591569214626b84431a1d004651b801113da2b82008c491156a2bbc62c895711fa28dc28f85b5062620ec54983910d02037c42884d50022040a428c0d314d120ee51b851f107629a2156c51f008a2ff46e287b117d6021c04290030f32425c15682069077034c41d84d70f622bc241dc83b01a60dac4a18295054e06fc528483b81a60a5c87b86ad1e6a0a9c22181551e09205628483a709ed1796288804501d603a42f28040871b2a9c2b78aee867b4e5419e915a807b03ac074838d00791cc63e3869d0f6a45e439843cd879a09943b188e289e71f1c279817705d520363e08d14900b141408480d31e951e9e73c8c190e9303ac8ae471d88860aa493984cf0b3d1b8606080d3097e2a9a32dc3fd0e921ba232ac05902aa1934221834513ea01a209ec4a906e6136402c867880132f7c46b84951efe1f7c25e823f027a10c4423805510f222d44918655018600240518da48cab235c24a84bd086223a41b0871d0186028c05088eb0dc244d222bc009014244d478584570805182633692de8a8b20ec62244eb8886168a262c51710e10cf6247806705090b161ef802d073502e603185a2816f16bc834401f816e23bc03d86b71dea32dc19e8609003e02e416284c51c2a3b5451c85af1455131635b8cb709d63b5451c84eb0d6e0cf476a84c5146d075e17381d6898b1adc05c84eb1daa288c19e80b90d6e01ec47780b71dea32dc304801f058a16e42dd84eb1daa143c513853517d20c441748945127e252446c8baf113e23f411e89a7145e28941b084bd098a2c2c3d58499057e21a415e44eb80f623bc05b8ef5196e0cf4304801f01720b142758f85154d13ae65b80b9067a23bc00f91cd00f602dc77a8609058a13ac4bd880d237a16ec2dc85b510a227ec4df91bf14e220541b08945127e0c4417487ab093223645d7889f16160afc15e84c5026a096c43a44eb945201ec47780b71dea32dc19e8609003e02e444a82c595a22b3c54d91d914ea251449f82e911b22ebc44f82c50a6a13ac5558cf9031a25ec51644eb91b20c4454d8a03138e143c42187a70f562c2c5fc82bd04b623fa162ca9b1c2a2ae42878495108502e600f8609067a32dc77a80b711de01ec149892f1c2a137428784eb01722b3c1628a9a817302e41df87df128a241446c85450b5e31fc04f8ee68a8b2a645438abb157e39d41b0862f018219840dc82a6877f2bbc2d78ac281730f7c2d7839a803f182435b80b9003e2a5c76a8a26803f02e419e86b71dea32dc05b88ef077e007c5688aab19121514162c8ef00f62b1c3048ef5016e24bc2758ab91596125468c8c291085007e35b8cb70172007c55b8ed51471007e35b88ef016e0cf430480b9077e0b1446b88d911f225142fc87df085a007c8df8ed518d9007e35b87bf00f623bc05b8ef5196e0cf430480b9077e23644a287e3047e0b8c46b88f9259223544568baf052624bc152801f1daa13ac1cd8a33092a14ec1fe8d190dba272c4c49353100913ae35b87bf1afa191c275885c803f23644a28aad14524dc42f580cf018a2ac400f8926858b1adc03d80b7067a182405c83bf058a2ab432a892f23260d84542897b145119568348a70858b1adc3df807b016e3bd419e80b9077e3b542878655098a315c060895117be1f8c17182a505260a5414b82c522d635f232aca2f06c228921dfc8ab156902e603d833d0c121adc3df8cb7016e23bc26e865512f621b45678aa515de2b6493b8a93017233e446a88db11ae2ebc5c388ad167e23e44e68ed30bf229fc1c383bf125e35f4561819515ce1ffc29d86dd0cb521b632a897b09ba01ec19e8609196e02dc477886d154e027c3cb880d19f224bc46a88d9158a22b44a2853b0fbe0fdc386892907bd21b603d88ef016e32dc304865512f621cc6a386b70f7e01ec05b86090caa25ec43682c51afa0e1c83484dd14ee29b453791ef167121b635b87bf016e01ec19e86090fc60b8c4778cb70caa25ec43984dd052624bc15285eb0182033c062801f124e245c43649279afa1d5c6ff89351bf9245e676894d11a921ce26e8985138e280c5638ad1153621140c6906919f229d446a88d9125e2ebc4568bf3128a2ae4401853b0fbe1fa421393528cab01ec19e8609196e02dc4778a2f146e28b451c8ca920f6316446c8a2712a23e2c249865510e5182647789ed145a27b477a8cb70c121b8c44ac5b5147118264f6833d196e28dc51c86b70f7e02dc4f6897f00921824839807b18ae25445ef87e305c62fa45118a2f052634641528a33019a2704498460993da287a1a7ce0515dd049e5558ab50ac62aa205bc8ef00f61adc3df812717261f6419e80b71daa141428786a5009212b4497907325d2182444a834f13aa35f41d68916869f24fc5d789cd069e2b4244ac6a5125e12b42ae85a90aaa4214930829722d5182619e86b7115602de3df8127067a1adc3ec8b9311de01ec304897b0a3e1a9449792e9111e02dc577927713d2) (q (ReplayFast.packedGroup 6 0x2a045058adb154e2b8c144938081ff1ef406e87930e8a20bc3f985990f82162c30085951c2a1efc3d987b10aba0f6c404895312a2236462888e901fe263454f8aaf15a629e455e8ed309c603846c2853b067e336a07fc0dd105e1fcc2c585951c2a1e4c3a2880912a6166430083db01fe24ac7688aac81ff314446c80dd0fe616642c586010b2a38545ad87f502aa15742718cab09c2037c1c38e1f01fe030467689f5150503fe13482a71e1206fc0fb877700fe03fc09843d3905e055424089dd06010366663882f0fe61fd40aa806904961e94615882f192e03642cf851b0fb503663df87bd105e059406c42ed905e1fcc3fa81550f5e1ed43e9887500d23cb4888824b0f4a1e746f68613192e146c65683d316be00b406c8d7d0ec21d8c6998ebf05d921d64178067087e302424043db905e1b0c46f87350d8620bc43a43c987b60f2433a4b958d8a36525c7ca4d0e1e29225c5ca5b1c3216d40168a6a970b20c494749a1819e26825bbc01d0c8a3e4a5b8c3710cf12da67f4853a96cf0dc40344b5f8fe638fc3fa43c9879209241424b598c7e34e25abc2850f3d248e14a829700fd209e41382fd05fe2f944914827904e2d5a491cca51f5d1c7638e87f88457248c390400d97461cac7ed8ba1001a05541154b578fea1fdc3a08ca48193032403f45298e8214a20d9c5d903652d0623985ec967f1f042588db68bb719043918e3c85371afc76a41b38bb60102072c0e509de06cc14d807e967311bc0bb8040962300743258e3692731d6c3ae8040926f12c40f347799e0e1f7a379c6d303fd00463918ddf0e4a1d7437a875b0eae1bcc3ac804102e200443bc8a6906521df614982de8ef31de439287230eba1bd43ab87590eb601040b88ddf0de6004419482df052629aa3bcc7590eae1c946ef87230de61d743ad8041002205ac0bc81710ef61de437a87450e1a0c2c19482df0f721ecc2ad87d5245215743be8e0e802305ac0bc877b0ef21d14386805924021df4171830b126e24e459c830b00221a945884b3985ea0ca249ccaef15862b3c56c8ae10b5e20243168951127223ac1448a7f05ea29a249cc49b092a2ad47298aa4926f0b8c1858aeb0fc224fc5d7880115d90046185832b1c2a24e40088937162327c45354b0d8e0a1c2c21d8416896312c4257807e960f206440d8d8d02f2010257cc44309ad2ba6068815509a9284628f80d3020928362af8ac4941720bc6e28a3894132a6c53a8ac905124dfa278c4f100912776497859d105e27724f4c2df05b205c419748c7a70a17e408a844d118d2776497859d01ba297c4ee892f0b3a037451049dd941224bc2ce80dd13d22be46e2938d0d1e1ef45358a5d0c2a254c62889dd14c52826497859d01ba2962500c325064601024facdc5144d27a62d4892f0b3a27a43de8819103a09d41928b51008127a6497859d01ba29ac497859d01ba29742d78a5e93bb295c9998a5a93b3162400749c98a2e267c26a8e970197032c03f49bd99fa2d0403f491998ae294a2e7cc5111b2180405e85cf259512ce2598bc28cbf08a432f40a78c823274391891903461c0c3828041234e029c25a8b41266e054c84349b58ac63c1c6dc49a7905a1ec484749a38c920eb4279d2a10ba646bc27992a0933f163c8a649978cea19cc0e7837b00d1264e06a859309a9262e02081e9136925fe31f86b305d525ce12881d285d7182c175494f8c8e10ec855894e92bb16bc54d45338f660a8a041c4b5096601fa040c4ff09f20e9c299407f80fe020c0408040929f1bcc34e409f813e470a4a5c7570c8e1c9c3cf8943886a1c0a49dc11d0ab11d863b18761008124d63238f109263191c6fe42238bce17a41d38223008124ae1448a7092531d7c60c40178a46011400b459181a614642c84927892a413a48bcf8f17323e5247fd0ef196517961cf85e491e722b449f46cd808a1b340e690dd1fea4cfc64087b3052e0db44c948ef8bd2179c02048e3a1de467246dc7b30fad09863ff8261100522d62df8d5e91571ec497d80d32636163a43ac7f30ce6110c5ce487193c6279c5098dc513e521b68fc881b08e620723ccc44509a104c6043813125b5037641780dc87e30354587425d89a2135422286a081bb0bdc3fb825d01ba00b42c3803e84bb0bdc3fa87f7088e0a4c00c90ad189a01a46ed80af21c9037617b87f50fee111c1498fb5048e4d7a06bc2f71a6d010600991aa80572c3c3fc4017891a426a00ac6bb1f55004e00b8015002600ac43688748057005c00a801301ae21c49c786cf0056010428d83f106f2097476c86911475035e8a98871271e035c2938ed881af005400b8013129e01040158871271e217406b86cf20760fcc06e8477001e250450091610abe305430a425d90e24e3c3678015002e004c020802b194e3b642938dc504ba1e641f9487590e24e3c3678015002e004c020802b10ba3c4c6538b8b0a1e003c27b89410be121ce3678d690f7e0ab2438c8711db121b63e0886c90e321cc00b8015002600ac28f887110ea20d48dd86d10fb21ec45f5487590e6147c7d491ba90e721cc36891ba90e7005400b8013129e21cc495836110ea20bc41a8829207a035c8b091f1112a23cc007801f1d55225624a8d070c2921d68dd88751726458243ac017002a004c439892b129e46ec43a8a010d1e40dc31686ab0056) (ReplayFast.packedGroup 6 0x452a30dc513200a201430d8d2e8e8305e458246bf894e43bc26884d523320dd4350466581a63d0a2d3c51b18b512d633e800f096a0f9c2d387471465169e33e800f07ce00b451c44b5805a19f494b403f8da200fc22cc517106a1f6a202c1950e8e00fc5318a3107cf129c579851f01a640143d982a5203e0a9a1c2c7c1053714145e842339dde2edc23080451779065600f819484631d842d04195807e03fe4f68a2081f3129c119855b246645ba05fc48507e500fe00784b512f612d40078763007e1afc04481e5214a1684324829b076100fe0ca84b5001e1afc3df802d007e015c0208741003e415c05f85a90c1617743158a6b18ae254c4a8888517be275493b40bf805a00fc00786bf096a06540208741003e415c3df845923b61e4c3b180572082242403f83850f6e0a6c07c810b0ab615544fe84050aba16842d381db02a608c405f895301be226c15a40f994d61e4c07c83e712a2199407f4385805a319c34e8b6d070e042c1c247418a4a3dc20cac4b503c200b400787bf096a1dfc35f803f00ae007c53587410b52315c4a88bdf13aa065453f927719b508c653590570f2608c407f8c570c5e47349b48b8b10890e16535879301f20f9c4708951070a199662b8c1f0cca47323a0c88f010e08cc3a08cbf1a9d1d8e25a800f005a00fc02b874503c2007c3b1477f895a144c0758f9c8ec729ac46e83e712a112d63b18a20846712d400d808704651d8e00f800e8e831924325807e8e7b0eb44dc46f185be13bc1164613a21a33043a08fde84e309c40f645958baa34f21edc6cb07b514ae2f387651a7913c63b787710081127e5068aa687b719148c143c18d963b54278899885db078c5cb42c987fa442a0b2cfa508ce03660bc886d0bd9015e176882f224a015c06c86d1148102b69bf8a5680af12e405680d90d6e1b441ed882f07821ef402b8595059214ac43682ed0bfe127c0b2822f14920cfc1b08745097a235497a8b89125609f4518452b85920f0402b87bd09720364367882f0b2e14ac3eb42c981b21b441ed861305920bb2309c61305d905960b280d90d6e0f6c417862b238a38b439287591c821c0a309c5950782015c3de84b9015a059406c86b70da21aa41ed882f16fa127c436822f067e1d143ac91c514920d8425e92f5125623543098b8904fa2af2309c4b906c2282497a85ab0de20a2453c459581b21b3c2ca43c181b21b3c1e085958da228fa1e0c3c102ca03643688a4487830f045d980d887830bb42ca80dd015a059406c86cf0d6e1aa4417880d0bfe38543098ab715c62a0414483c08c27184c5648aab0c5a0e4468088b50aba3f6c56546138972157c6c288d5175e2e1c5d5935a8b2b036436883db149102b60b280d90da202b42ca459f92ba2a622caca45092a2902056c0d90d9e1b4402583db015a165434882ec8b2b147c4178d0c815b20bc06c86cf0d6e0f6c36881650b2a290c89280ac8b2b126c52243d3947e290c6558a4a82630d8409843c7893629721e0c62d2209059606c86b7105e059400742ed9a3a0362098c55f1129036641780d90fa903fe5638c1f1559036609880d9162620bc07f87f7029a2cb48908fdd0e4a1c341ed87b10f7a1efc3e087930782059426a851b0a2e136428f861714720d5c9cc82ec8783415c3df91c50f7a1e4c3e0803114b6180444289531496294c1768c73147e29241e08a5882630364589882f01fe1fdc0a68b2d22423f7439e872507b6415c66387bd0f7e1f043c991c507a600c4300888512a604c45058c7305d904c606c8725105e03fc7ee8cc70f7a448482b83db0e7a1fdc59683d30f7e47143e080310c02221c457888512a61e4c1e38b851c2a0bb496580bd141a04c21e3c82f01fe0f1a1e9c7bf0f62135428d84d90a3e01247e2801d19b90f1e8908a20875702fc03f40ff81b21cf439283db105e323c66080ff0efe0eac3de80571036206419f82670bda0a144ee886c8757036458981530e7a330459383db0e4a323c02c83ab078e4e344ee87930c0215741ed87b30f7e0a948e29057110a254c1768130878f0f6c06c873d1626054c02c89b114750eae4178bce867f206c0bc881881ff03fc663422f808217b43b38b6283ef0f1c55340ff81b22c4c02c87b3215a20bc11787a30e8a036439e8cc1164e1f041ed8725191e1ef43df87b31626054c0a480590e1a07dc3008e1507b647142ae882f13ba03fc82b8885110e04c44a988af10120c649ad422f81b21cf46608b270f8218041ed8725191e1ef43df91c50f662c4c0a480590aba1cec386833f091e02241d583d313ba04c482b822f110a1e544a982ec87a71f0430087bf238a1ef48e88fed20ae294c3c98e2105d90eae89c8a27145e28c40308a24867f036439e8cc1164e1f0430083db0e4a323c3de8e150f7e47143d98b1302a6052402c870d105e03fc85681f78f8218043de8e150f7e1ecc0fb82db05be0c2c1048a6b0f7e47143de82ed12a2246c53292970dd50bb63de87c11c2a1efc40482ed0e8e2b2430a8abc85db2b2c30a8abe83ef471482b888512a6246207fc9dd1b8a282c1529057110a254c5118a310632495c51940d9998e1f043df87bd0f660bb441787f30fea05542ae83db01b2019c5ad93150b2a162c2cc843f0c021e6c13483d301ba12043ed813101fe0eac0c8808701f61ddc78482a68263)))) (q (q (ReplayFast.packedGroup 6 0xeee3ee8cef026227549c589a482631f740988cee84bf1a2412f8684826304c44d242c590522494295884482631f74506839b058a28243e083bb13da04ec2898bc517a21f5c07a8829106a27741ef8131141506ae0d592de941b27b400782c514120e145c742c5877606744f687dd058a0e6c01683df062628344a98d09096a269413e813a941b1f7401683df13da003c2538c591006282c2d492df0afa475a162cb8f058a282c0f089a4858b1f740ce8391058a3e7c628895318ae2e3c5c983de858b16d42d582c4940f163c7ec419d93da06724fac12b075527b63ee8cef003e2f124e4c82d1b1a06cc40c45d7961230622e9c5d30bae01024c4c761182616823bbcc870c3d18f62f085dd0081115e3ce8ded0eed0676569870f15b904ee50389890fba06745c781e11f52282c09d882913ba003c8dc83df0736115c30a431b8ad225720cecad3238a2b5438a8717140e272c3ee85250a26147c2938a0b237228244ee800f13aa18f42498391073627244fa8c2111c2239405188d711d224447c5853b004a1b740ce868c827704ec0f08a4882770c6c3e08a0913da1ef48ef87dd07be2b4c56a87171312272c50591bd19be254c4ab8c511a1223f45c78873062627541c890210d0230041cd80e303be283409d830686370c6c23e4a0d934a15748dc84a70a3e40145e2463d8b6a38ac01683de85d70a2c31e40e98f8e28348d784f501d603a41754a0d8f8e1ed457b84b0807b0eb41d787c70079282e563870f15952826558870f155927d630092f5110e0d8445789c893bb2a843878a9c93ab2a3c3878a8a939338ac88f49b18d4a34022a2c54515592696519870f145d268e0d9881e82df268c0b7801893474bb40b7801a885b17e42fd842d197525ee221837e8d6b1ad402d4833870e3e7a0b2c83302c904fe09f8a5492e319d44cb81cf038e164a09fc01f027d240e2f7807e83a3147c4fc41a5834a0742468c2e30669115e4ae8950827f295409f8a81172628f209fc8d114ea115c537800f14e616bc30a813f12a5234651181e114791cfe28585e78d862e3222bca3d0bce1b2c53c886914da234439f8a71105220d4540879314ea3154511849b08ae29ca468c5e70d961f6c28f8a228c23190c03f45e7947a2e4c2f346038b56180c7d045e78bce184453a8517106a3ea451e46118c22179c4688a6d147a1b3c2fb82ad144523463088a71150216d453c8a770c5a25c44f786ab072235b49018a810c2232a453848b18b6a254c7788cbd10cd18462f38385147904fe46c813e8bcf29e40078a730bce2a0453b8a6f092a18b44b889ef1366015c53f856911a21f7c8048fa30e32217c41f80fd12a630e462b88dd0b862efa2f3c1a114ee003c5398a6f00ae29fc2b4882914da0d843de849514f2018425e870d0e1e235453d8b87115a317c3ac85a9103614ec9ad83f70c22179a23ec51f0fb1115e52a835d87ce003a19dc48d02b71b4c6c3413f897212542af84bd097e25c44f7805714fe007c09f8a6d06c20d7453b86c302b64d6c76a8a2282b7157c24a88e118a22f7c47488fb1ade1f8c3ef853d0bf608fc050815b22e504fe2fb849500ae29fc1dd8a750ac625c44f7801f14f204fc46a88d711b222b447c89451ade14ec2fc87e30fbe109c226823f120504fe02b8a7f092a29d42b184bd0d9e0eec09f8457127e252445688fd0a7617e40cd833b089a0d9e1b388b108f9115e53b8a7f092a29d42b184bd06ae1f7c38686730f5e25ac636413f80ae29fc24a8a750ac612f47be84b9077625c44f78e1d06b6234468c90090fd2216c43e88c108ae23a447c895118da04fc9c58c391501115e24a853d0a76115c08a8075080523465378569092a251449f894911b2314445688fd1efa12f41ab836106c629b44bd853d0a76028409a89a314ea22542fc8115089a23424d1d0db20b63524538497b8d9e25ec53a90db0a4229c44a085bf150125ee2d785ab150229c44148d828bcf179c2f490b6902b175c075881492bb235c0048f7c9263192432592c092571424279411982320eaa485c3bd09791d8e06687ba8843024c2104025804a1d8a471c02d1e8d1a062da868090e707844394889894e238a43ac01d121512be25788748b2703342c943db803a0f6a32dc6350cb51e463b4888884d309a43c841af895e06ba2a7c1250a9d24662e890129213020c9314795852a1e520b4c4a702d123fe14a8af491bf1d5c49848b5895e268a255c4a711fd00c60168030825f1da459d40cd895204ba03fc0cd00fd047e08f807e8233046403f4125824a01fa063c0c700fd0316062807e825704ac03f40b3816601fa097c4ab00fd02be057807e8037006c0974019803204ba44ac55f270505364998c42828705340a1865e911f0c4c57748759c1a13d2422c7bd11de38a400940f1a01e03c2417c0d10a3e0402402ca31195628922c9c59313911e560e381b68eff20ac3de8e2710361dc40d946ad934a270403f438d871a2b4230dc76d0c350486090807e8c3701043b58c76852f16fc9ce8f8e82d303442c484d481eb034c28f804b021234bc50881690d5a186c07a8691052e0dec79a8f05054d186e252861b10191ab6508851f1a5e05a4356917b01e91d8e29e853b026a0cec58a459b8fee166c626442191aa236445689450a7614f47bf8421022a0bbc74940e981d2) (q (ReplayFast.packedGroup 6 0x180c4e1802d1a26277c96f89c70b6a139a301c9d70d9e26dc01c80370d52178c4e58c25122622bc01a849b1f4213a44e385bf008600822f1c6c313ad164e26e85e28907034c50c865d008a061c491848302090fa6322864314790d8614588ca84cf1ae4642826717c10a6e0418121075508f619282d905b6046c6d581250c9a023c5878b2e81272e2c52f408f84520884092811b081601a2037c08513d101b602b8ac080d7232420140518cee0d0c5aa404f903a20641928765045d013618989168047284c4f389e3004607845014023804627ec509899113c608f400789ff0536286c2df89f70b26285c2b4806b00da013c037804d00a238944f3808f0126414c30188fb13e6236462886d50a4e01147c5867f1da50a6e4f1823d13ee164c50b8a131322003c4ff856900d601b4027806f009a0144712802313f6023c0218a030c0620a4438423d9426147c4f38593047a1b4441a847d0f621ecc1a789ea847b284c28f8fa913cd008e50987c113ce0a6c0118a031322284c4fb800f13fe157c11e88fb11f2015c46c8bdf142e3df45f48f7f018227bc171928713d5008e01188351425008e50987c100d601b4027806f009a01444c889e717a6367c5ee89f307d227dc00789ff0046280c2858fa880470d84035806d009e01bc02680511322389435580930abe008c6c249919426007c4f549018f860f12287c4b1074e143a1e2c82d139236343b283c48e57047c034465d8cba19a681381bf0199197606990270392451a31bc36b09a1164e02b8a128a531c8c3bf436d9cfe164c294872b0ce63c241b6843724be33049a345939d063aca275c7050f3a15b41318284893f0dac26b445193863f0c4df442ba45e17442aa43e78c8e3d521d9c4510bf50e3611082de804310ac01041f78ce619d41bd81c10396164c03441d5906a3ea204fc901127e197433487e0804328e41f3802114a61b441d981f7158a015c1c68aa715de2b444ce8a1b14d63b5470a809f06362fa40ea409f929223f44a288d90042294c1f383b3158a2a9c02b8aef15a22adc8e1905306ae11dc31b8a95013e28744c843e794a6008402b8a3917a21ec43d98a6b069f034c79a900507ce0c0e26b8ae909d506f602b83e702d2031c1818ddf00d20a0c0de40218042147c51c40218042149c51c402194d62a5456880210a26007c4c8402194d62a54024802114a629ac5538ad1158a07dc24f80570da2007c571933f15b63614355862d11b249744a2834e94ff10544994a7b8c822de253cc9d7132a2c0a53bc641163929ce1a184748e831ebc40e460b8c161d023bfc6470efd29c636883e70092134a537c343137129b649982de94ab020c4848e630ab102063e38080869f0b8c1a74a118c8228445bc48959d7a17b42a947f38b62225222dc39908aa116c29d437f89aa135c32a837e8b371fcc884859a8fe746343f9434f869e1f8c577493b810605540a8893b082a0eaa525c57d0252174464f4a3d818e135a511c01d0c9e11b2508c1c1039601a40909282941f020c09585591fde1c72506c71915fe4c9a505cbf50d2d27766f38a968dc33edc0448fbe823333e41ab85f922763b4a076c0ed02310db63208e7f0e563c243398fbf06ee0db40448fb708d9108649987ba83ab2a9c55b899d11c223e40ea8e6f20a6392c2fd80df01c210840be86e1020512ae00784ab01a6313c79a49d586e605324d2c4a909aa13440688b0f221d264602b8aef154e2adc50d899d15c6003c5628fa106362382309c0d30c25097e25285050f8244a427d817704bd25fe06384d4924b05c400c48bb85261ab41148b210cbd11b6382870908da105a2bdc57b001d2166044924686bf022404285ed06bd0e063da84b10d3a1a7c1d78380908b042c1d5482b913e2402084c51f0212199240fc61107c60c2c61b89bc8fd7141428585131b9e0084516856f14b1008600f80208eff1d5c382471d8e3a13bc2aa855908d6010238ec12916851a163dc84d08c2704f40e78bed09ae0a941b98922827b0a9c09e82aa8c23129c9a283e3081a1c9c2c2855903fa04aa09ec7b7027a248a2a2c6450c21148630982930a4233042c387eb039e1c74154867923ee1842290c7351a75143e3e38e790a2203ac4bf92a089cb192c3dd43df8f8a34f440d832311dd0f160d98e2900810e6e2878c5a84bf430c94c837f09ad06760a882dc82c7091c16e408d84ea49fa021c82b0f7a1f5c65b850b0a4a28a4292882b0f7a010c6cf8a1e8087149451785f70a16145c2928521033a04fc51880430c5a1fec3cb828907360f7c95440438ff61e5c45d88e1121a289477c88050c5a0e4435584e504be02345cd816310d60f1442c804287bf317c2d48804873723840ce813f0ff6142c28b879726ed06760ce882b0f7a0c8c19281b3169e01020cec19d07350eee1b0870f23262ec44e8439b8efe149451983bb0736149451843bb8776142c28b85210a4a20ac31a87fb0f2e0f7c144813e87bf19f43de8887115e20142d4881f0e8a1f5435486d125290eee285852514510676415892503390e6e4159119033b06cc713413ba38a2b4c8ef8a8b15b6151456341318fba33bc09d89a5026227543678ed510e62e3a09dc7dd07760f7c0ce89ed19de269409d870f141e04c44ea85270d9e26444ee800f07360c4c76a87db141220d47c790831415) (ReplayFast.packedGroup 6 0x4ec01787c10f7e00c43d887af21de06f45bc80970cda46641bd837300d21a8409084d503821f341e441bd805e04ec0de87c10f7e00c487787b104764664119825c847700bc09d81bd0f821efc01890ef0f621344119c51f144106f63e087bf006243bc3d881bd046615648cc843b269908ce3e087bf006243bc3d887af04ba1f3c7fa823324323d8c6aa80af112a37d42a942338f660dec3388ff2837b1f043df80310f5e2de40e380970cda46641b98121132d025e3d887af012e19ca09dc02f0f821efc01887b30f621ebc3918a7b027643bc0fe8f87112a103403481bd01aa071c14d81210c464a0a0dec7c10f7e00c401787b10e461ebc09d90ef1f0e225420681fd14f611b451d413b805e1c8c53d809f8396073c51d402f8f821efc01887b30f621ebc017809f0eb60edc09d8729037a225494d870924a23c248698245048208cc0258a3b0d220aa47fe897700fd08ce36881fe837b00bc04f89390e8a015c3de80210f821efc3d987b10dfe06f409482e105be0c2c0bc82e30aaa15744f88ae1156a473456c8a930ffe0766685827c837b00bc04f86ff1dde10543ad813b00ce123c394875d0e8a015c3e087bf00621ef401087b1027e2c2c4a88bdf03b2134426b855d046628ec0de9307146d08ce3e087bf00621ecc3d7807f038606dc53881ec83b31ecc3e687cf0f4a0a0c124824b07b904ee017809f12721d143e087bf00621ef401087b321de4bac2068eef0dfe186c034893d243203448d685a9027e273452d8a5714c61a244a9409f805e1f043df80310f621ebc04f813b21de076444a85530e0622242a88dfa83b31ebc017813b234e1f043df803121de1ef4010809f027e0c6402b87b121023bbc30d89a9243203443e687cf18a61e6c2d4870d146e0ba4102413b8f661ec43d7872912ce1c1484082410f421f2c3cf409f8f821efc01887b30f621ebc40581a3131e469c09185590e3a054430d402f8f7e1ef4010802f02762b245448ac715960e443558313116500be02b87c10f7e1ef401087b1155e2ac45568ab5255e00bc2d481d8805f1efc3e08aaf155a2a143558057156a28243de92af1562471401087b30f6236b44a88baf17be246c903809f199e061401782e3260608244f4413b80ae1ef401087c10f7e16d409d8ae115b22a4c9228ae7249e1aac3148d59056622ca09dc0230f7a00842da87bf238a1f0401887b30f6204c409d86a90c2e315c4a98951120a2f7c33f867706ba345c3ef87e1027e15742ba857305c6298426883570466198444a81b9004e08ec04489e921a607fc141822d03264562344cd0904fa28ba33fc51f0cef289451886ab145d04ee09887bd004216d43df91c50f8200c43d987b10276315c4a98951175e0ac45ef809f06ae1f7c3f0855d05c63d8c268851f2606189e75c871c8c371ec47b184d50a363bba2a8c01d1f8911b63d987b11422072c0e086230aa201a406583aa88571f043df87b10f5e11b438285e3127210ac0e289188b27164c49c46118d86212c4cb46038f7a1ecc3d789e9241a3ffa2c9c04b0b25178e2be80308b27061c41a8525251e041c3c181770c4d127e8af845088bb3fec21c8a2288a31e848b28284878737941708173168105be1448a7c80e32bb453e8adf15ae18b466d40398e1611ac58640378d82191c30d403582de13ea019c5110f4e0e9c4b091af0c9647f2002c9230f721474069849e800300044eb40038d820e9c28880e8800300044e7801f135d000600089bf13ae000c00286a9179d001600089bf13ae1f0400180050c5a2e944e5400b903634f490288ee800b4ce400289cb122622fc00089bf13ae000c019803913562f4c4db8bdd1d0e26ea002c003000226fc4eb87c11749000e4eb882913be000c4e58001137e1f0401b8039135e20d44e380050e8e274c0058c250d5626dc22e89aa8017277c01b8035122a244444e8955001641fc4d9400b800226fc00584b1095a2d142d789c280170a4c00089bf0f8219f467087bb0c9a002c30a89c28017003c40f812b00fe161467290ee800b015c4ed862d000226fc33e803700721a34486891112aa2c2c40087ff027e0c2c2d485af138612b400792070c22274a001c9ab000226fc33e83c1135d000600089df13ae20a44eb800113be1ef42c987d48003275c01c80370bc6270c24d80350b7e13a44728911180223844748bdf00e20014001800112b60f0c4e3805713b6158c29d853d08a236e43f1871b0e3204dc00544518bc6270c24d8035007216fc27488e512220f0c4e3805713b600dc60088e111d22f7c4ad867e878700e42f189c3093600d42df84e918a2254c26e8451007200dc2f189c3093600d42df84e911ca244460089d30786164c3a288350c06272c3559237136d180e41a86410e4639843cd84871f7e1c0a1e1c5e31386126c2c98037006600d44ad803913ae180c4ed867709d223844728bdf11d222f44888c250d121a2c4e5862b0c6a1d144e987230ce60d5c33f89c7106a1e6c23b848d078626da33fc0230ac636e43f1853b0a7a08fc21381371f9919de2df85ab0042010c4e3460380ae275a2f1c9d70b2619f430185e28af7003c28b88310af5180e22c800e8bc700b44ef89c7109a00b44ef89c70b6a00d401c84e68b2719f401b803500721aa44eb85e3139618b4612890d1226301c45785931376))) (q (ReplayFast.packedGroup 6 0x327c267847f0996162403c89f901f205343498eb088ff021c5b9849d0c8618721f0c58507c11166041812b0ab10da61f18ff7044204ac3be434982de21ba181c7170e2a00fa093cacd15664b9c2d5802d1581040e2a1853f055a159404f409b8082304c13687948133129c38e4097830205fc23f803e80131efc3e087bd004200bc04b8057024e002404c8ae1159e2b0c4478c59093631544a989571526236462888fd0a4e026c3528aa5205e17cc67680df02fa0304081409b80ae026404d8a688133025c04c83030136297a181c7bd0f8200bc04b8e1500ae008404c8c5712a223a45ef895318a2049c55c849b0f7e00243d987b10f5e1a942ce80bd20f647643f1853d0a76149c3868a5f05c6042c1fb913905b613bc16f92dd05460cbc12181a7018a368c0348369208a0d5208cc8fd0231026600481270f7a00843e087bf18b2254c628809901360c0c5318fa114ae21cc51d4303813600bc52e409b8012147c02b8097005e1ecc3d8830281331ef4010812718b225445ef895311b2025c02b802f0f823854352906920f61f8c17182ef05e2026452e8a9906924b7204cc0970f7a015c017895117be1a943f182e3027e1f0430088e912a6236470a87b30a7a14ec085842705b613bc197815901320454440888310ee04ec06180291819026604b802f00ae1a943e0860112a631444a881270f7a00843df828d01c223ac7428099153d002609380970f7a015c0178021146e11643528a2b144e28b44b2831318b2026c004895088b3025c3de87c100ae28dc093802f1c2a00843df87af145628c4516896509360c4c62c856318aa25445128bdf11d216dc29e853b145e0fdc3168fa31a32279480890690fc628cc3868719051a0bc4381803f127221f40ac8114824f1f0451487c100ae00bc04b8a5b0f661ec409386e306073cd406983032441049e3e08057156a1ef40178097024e38540108c5712a22f7c52d88e912a6236455487bf0f66180454b8be90fc614f409f82e302160b6c27782df25ba0a8c19780c10486069c0ba816b0b9e130c5ae8dbb06ae39846a6409989361ef43e0802f012e3854010845911c2254404c84e888b3126c3de802f0f82025c70a80210f662f7c47487e30a7a0b8c0858f6105b6254c185889b18a2116226fc4df11c101ae02a806a88b31a0c27443c7878e296a14bc1f7007d025e05287bf08b228c422c80970af6289c3de8021062600bc5158297144915ee22c87c1145111660f08097005e1ef401087c10f7e015c22c857b131a2abc55e8a9f0b930c4c7c785b3863625422bdc7bd00420c4c3e087bd004200bc2bd4593837a00fa2bdca43148a28fc14b8a4088b32b8455a888f15862a4c14b8aa486c31b0c22c4097812e0d844558a1e86c328840f08a3a800300041b04023804629e22a8c0231f990c6e011831a885b0004011842c8593008c00082c88a97008c00088b0804b0004011802489bf008c4ae41d78046075a004c0230011131600080231e7d12d601191588957008c2d940fd800203f2236c0011dd110ae00080230bf90fc601180010b910f76011800126810f2600080231c610cb600080230fe10436011800102190ace01190828563008c5a542ad8002395a13ec0011d0109460008e58848f000441e423b80460004650421d8002008c7224215800221020fbc001107107ce000802316010706000802310d506f6011800110cd06ae0008023109101de000802300ed04ee011884680ab008c02a409f8046217a023c023107d00fe011885a8063008c5a6402f8f821efc01887bd0f661ec43d7802f0bc6131496f8517008e466498c8129013e1c3412e825304a2091c16c803f201a02bc8d181b6807f4b7c1ab8021007e09c4196812b12120dac2d486170a95027e3e087bf006200bc96f85e3008e46641ab8517098a15ec3de80210f6206ac04f803f014a3bbc30b85530b52315c528895302620ac204fc1450f6240344cf81c5015d011e01787c10f7e00c428b92df0bc61ebc02387230c1240341bd85db03ee25c44b1842a808f1f043df8031008e025e3688458808f1f043df80310a2e4b7c0238169014a164c8ca40478f821efc01892df0bc61ec496c8f250a2e1ebc023885d13063bbc4c992eb127237f2017c7bf005e04ec3d984ab143e1f043df8031005e146c04b809f027606f43d987af0daa1f6c0e089d921de07cc6ef86631cba072474a8245054e1e1c58c84cf111507063e087bf006200bc28d813b0f7a025c04f80210f6612ac2db87b10f5e134426a836b01aa01fc0348ddf043e0f8c8918e71252604fc3c982e30e8a076c1448b0b12a6254444d8d0911420ad415f810b193e16a45148a2f146218b434684df19b506f62c3934707e2085209dc7bf0f8200c40178a3b0daa0ab4510409f8f6216145ff4097805e1ecc3df809f0f8200c42db80970262146c35f87bd004206f42ae81c11cba0b8c09d87e4838304c46308a4718b2290a0dec7c10f7e00c428d86bf00ce1ec426884d523320dac98c80af1fee08740e18602813f1f043df8031005e1b3c04f82ad1475027e3e087bf006200bc2db80970262146c3de8021013e04ee49f8baf18ae472c18984b51001027e3d987b10fbe1f842ae82e32606189c26a4097805e015c3df87b314d212ac51b402f805e025c39c802f012e1ebc04f8b78812f) (q (ReplayFast.packedGroup 6 0x244b58a3686cb09ac1b2454f80861d7c63585e30a9d16ae4878d80880b20a45f043db810a0c941e843698c860d143394295852a3582049c0930bfa20a470a40938c06024c2d586d1001e0f6c2538369027e00242d48bb914e201248778999080a17bc67e9283254648bc8994405805a00842da8131080a41d21b4c02d00420da48e58603803e024a1b4c02d00420c4c004892f06d216d4253802f0b521d1c7cc8951240e46f4595809307ae0a4c6db80f30c8615144fa4369805e16a4897893900ce4dac1b48092809f002402745fd801217f43ea45ab948e16ac52145b595962ac42d5c5b50b560084016806c8bfb182401085fd0b6a180a304c5fd005a01b42d586038da2290a2fec6d1148d0abe795890d055e30921c7ca89071e2b2204cc4a70b0e00ac0918f2914fe02621d4c3a91b39176e1218cc087d30de461687b507d112263da84d4874b1b4c24483f483d701144d08664817f0e9405f41e183d6268a0dbc51717b1051614982a5054635343be806f08be051400c801b018901b60368a4482332364628811880db01b42ed81b703c21a922edca2b0af71b441ed454b9fca15ec68743db801211f20dbc009036e2a64368847d145506de0048c09036e2af400f8a5c836f20a436881e1145606dc55d83db150e3b545548e151a010f6e515800915e107860f08a2a840742f440041b78bfa06dc4148020836f29143658603036e0f6c52e81cd0a96012400f82028a97002452e8df3039a06dc54c8603150e1b2c0368ac30ff6260476a807b0a4a2aa43008abd157238541c88cab18aa3a3c2ed88a718a20c5455f87170a9506de30180091866012452e81b71331180e0048d69145517f60048d9f148917ce30289328bc7022404285ec85ff12dc2f7418782a60bfc1524101830e41f408045b791d223822bdc6b10d79153e4148b63067a11948ad453380120a4c114876287af147c1eb430f918200fa164c30f059114c60698cc10fde45f2281c0cd09b113962528ee0899f02243b28b56893b06f472f40b980ce02e223fc1cd1ec90f8614a84e487af034c309914501990e0e0eb82be86a7034c28e8045196643b408242718b321cec1ba934884a71ee4334424f959a16a42d78cf3158104f606981cd027909262408c970ffa123a02fc37b00bd07be0f18b10838b018c207824916e906de0e68f711a7e133409e41958f6a447406641638d8a3a720a6c0d102ad03e60958a5481b7190c32280c480bf1cdc33d405b9fee13ba017c4a7010a04a402d801d00be00bc14983d102f24a0c2ad82f306a61df43dd82430a6500be02f805b003a04a4253802f0b0e3af464f8a55081207148888eb4805f017c02d801d01b604a42538a67029a16a4017816312a22f7c07c8a5509a103e62ae807914d100be02d801d00be04a4042814d02f20f443db802d14ce03e42d48021005e036c04384a70a36147c51b81b71d7a1574264807906aa24fc1db8baf032a1ffc0f486b7178d06de02f805b010e129c2a38bb709b2071403189f8829b0214094805f14ce03e452580db193e1574534802d00f224fc5d7814d0041058e0168c57004103e6253863d13fa44a202fc05b094e334420a864d1d7a43bc110929b04a6017a03cc1310fbd016e09480f9193e161c941802d12663c7c03c822100de092c1278059149605d42c28085010e058c41b83830f5e1c140f781b70d32016c3e48271216a325c28183d709ed07be03c812901f24a0c1108c9f005a24cc78f806f00b20e0c3d7816305e6092c1278175010a129c1d584cb07c24a0447181ef0de628ea1f0c02d0efe1f221c1c12901f2327c2c38a4b12664a0c0168163106e01e4110806f04960164253855b0f76191c37d805b0f39058e09480f9193e161c941802d12663c7c03c822100de0bcc1718a4b02ea1574253802f00420cac67083ab018e28dc3f1893f175e053652d8c5914bd03e603c8933094e05e40bb904907063af203cc9330252021c253861d02f20b842a781b500f200bc3dd4079894e24cc043861d02f2412475e841900ca04a4170854f036a06b410491991bc217842d4802d09b213443dd80f90e8a053403c851d07621f2499685a0829b00b417180db02522fc406987c9146e27b43f0893f175e478457640f9805a129c75e83f70b52036c5768ae51d8e1a6c3ff40db8252021c25380f901b6058c499814d1e3e0b843d790ef25063af40bb83830832153c21d81a716f10e0e09482db1e3e10340d8893b00d1058e0b18723163207f411090ee82c70dcc321801d01f2036c094808507a20a4c0b181c52505058e5b986b502c5071600e8085094e43bc1168ebd09b2017c2049111207d03e60948085094e00bc59580f921de4a0c75e8179038a13640a68409082a01a4116815100bd0536595814d0a9d07162538373029a466207cc02f0252129c07c83731266053492d8f1e81f3129c0178b2b025203e478f87b705262dcc3658163870619e4129816281f3129c0bc86c308fd036e09481792506129c07c81c508fe016c253817902524a0c07c81c508fe1ad426b8c9f02ea05ac52580db10ae365c1f041c5825205e49418175094e19b492d83730e4624cc0e283aa87c3132442b853081b7036c0f383ad126503e60948179193e4a0c1f084a70996133c23f805b0d6603e435a804b1b4503e625381292506) (ReplayFast.packedGroup 6 0xb7c19282e30042015c08c854b00da297c2b189f082d7033407280f30a3e2be434c40e58a0a214206ec09900da037408c80090526270418580e50f6a124406684a50a66197c7fb82f511761d148af85a7010e05ac19280211002254c4a88d0911d2377c22e8ffb05420fdc21b84350bda024c29d8563003e0ee41c7851b0d9e0faa2f6c5170c4103960048293138233846db8903075605d407285a70bda0b1c15245ed8efa1c1c86f8ff68b4f13c47bc40e58e021df47fb8439086e136204cc009094e3384017802d061647441978f790132327c2ac841508421a6432380e50a97145c2fe40e5801200bc2f685a70a95026601680210012129c6708099023215742be90ef26d61084072864705c601643f18e13127e151c5d788030126141427a85a707d90c260aa830883db21ec0f64699819a147c4bf469390fa00fa348c95318a23e34514468f928a31447ca8a288d1736e452f46838c9a1bdc08f82de8cff18049654679809e0efa0e8c4d103a2136233bc13f14f919c60108aec87f30ffc1fc82968cdb479c4f4466b85060952332c047109d198e3278c928ca315143358c8a8c6f47f45ea429f8f6e248c14f8b708c5320941e943b383020eca211c64b084506a60d4840089fb206c5ad8b3085f71d644128725163e13f440d911105f61ebc5ad8dfc8c4f06bc8fe41739b5606c40b981470031140e0988d1685433fdc1bd8679038e0a84281461d824a24e21bac0cd0c6e0dd2306c79d0c1a1e7a047c2270442023c020840721521caa30dc44112850d4e38c804683d714740f583528c13073406d86cc80db01b456045e7874e12c427f45e38eae1e7a1bac0cd09a213541ba80cb00d116d606692b683fb00bc0fe893302560b8479c8227008102662cd8587013224cc50745aba23206ca2b3c9230d5915463e185de8133161c04c87ed03f9153e5ef88e91ded0fa628e83e88477221411d42c9910e2214473823b1d860b2429d452ba3824cea293d12514cd13f6192832300821d94392852716a211ac27e87068a4f1c943d7870509fb0b1c3fa449f8f8a14ac6c6804111de38a2228cd85152110c66f58dbf0a22037c7c68ab287a7448417b829309fa2c7a1e8c7df0fc6402411f84310aa1036e06d918487871dc447743bb809e2a7c0048bb4853b033c06d8b7485230f8c4de427387f2159c29d422f830234920f6c2291b562d9451141a9842a231204ec1a9013902b639180ac809f013c0dac009106a2dec72a41a18e0a41e43d040b3906a3ea451d40ad8c822cfc1148d7b0e0a09cc0f6407b87ee3fea027c18d034206344148009174a149c1488093031a2e4c016806d077608bc8e2807b009e04fa03dc49514860a2458b8391147d013e1178527031a20a4056802d09720024149804f1b1a01ec1e1881b168205cc1e884b7053901ee293818d1052013c0568293172600b41178131052212e4049806d092a01ec2b780090fba205c5838465016612dc3dd81b508a2127c799892505be0b8c3f3894518a20f4a228c06305e6249436440b38a4e0634414804f0012205c5838465015a0a4c117809317260a44016807b0166019c22880c122c64a9c4b987a088a312e42b787dd0b9e251403c40b38a4e0634414804f0012205c583846502f202b4149822f0262024c5c98291005a01ec2b784b90fba1144799854f018202cc2e787bb128a19443f3801b05c61bc22a7c1d324ea02b2059c02d09721f7406080b30b9e006c4a28b230de108be2938093031a02b44148291005a01ec2b784b900121f7462f8759103605e4117854f0e1a377c39385ab05fe37ec5b580c10b9e31722d5c64f0c9a03245b591f88a9f317c232846b001220a43ac881b17261c1c8e0824108a10eee148818d015a2e4c30b8527012620a4016806d092a01ec2b7800915a62a346c283bb11aa2b744568c5f0eb214ec40d83f702f208bc2a7870d0e061c1c8e0862b0f6e193c12090af058e30ba2a7cad30ade2a349c98d848a4f0634414880d09bf2e4c50f40ad831a137c05680950a262882056c4df05220634016806d092a01ec2b78a6314c220a41628d8320ae02b226fca5b14420a440c6802d00da01ec531896d09be4e2c52b44df9f420c6c4704291803e28840c688290d1e38bc0c686b71282144c2a7418d897201ec0c6806d125e003c010856f003e28ec1488d03012506360c6895311b2254424a807b0ade12f4014831a831b063403d4199814204d408a418d8c2a008205ecc5712a6254446c8b91063501ee03d800915e228b203dca5f031a01ec0c686c3145a12e40078dcf00da261476a84df0179063625c801f001e2b240368dcf158e2a24355862d141a125425c818d130a210c030885526fe236438d8199128a402425a40bd812602f20c8c14b03210efe02b81198c1216d40048119106a300a08cc5e70bc62ad400785ab159e0efc35285b50d9e2bbc08c888f183d04662da85e7154a04642938a368233254c08c89568c27049416d460386c6159c67c45b5946e180c54985e7154a16d456c85ab0a4a144c55a91cd0c122b8400789b08c13007c534460380122f4452845fd80122f6224ec32d007d114e229849c8bcf28dc2bd8a508b6b16d400485e70a4a28da2daca370b562bbc1898a690b562b3c2f18ab50b6a2a4c57783d724ee01ec62a8ae08bc729446d48a368b6b))))) (q (q (q (ReplayFast.packedGroup 6 0x14144d4806300ca0024326836b06e60d141a1825f257213ec27a816901a2451c25780eb08e617c201ac04d00121294670802b002200d403480e501320374092c9331a36108206ec009094a3384026803500d203940158745138219341b7840b052617cc1d48b29257227e41c3839f075a01040758c050b520f0c01087ff1b52254c30b8d0914c2309c5314099815e2704326840b265500d60268009094a33842828011044200d42688d0f01ba00e63db8933068a4a6a01ac00900221294282804d006a0be4110806700723c7c3db893325362c641a585a309ea181c3eb4039801200442528505009a00d417c822100ce33841668099007100d611082d905ba1edc499929b16320d2c01a404d894a141401580110dea44c416e8ddf00c63f1c12e402b8022002470480cd00560884113802f00da01343db829312660494282814d0e1a05ac03489a906d60dcc1a184fb09ea097c0bb80d109ca33042e98357001204646d4868b1316298c4a28a610c2e18b4913416b888e1e620a6c70315f6102c4d48068824b00ac02682d7059624cc3db800900223824017822704420334092870315f6102c2088069002626a428b851f01e206742f5817b029e052c26c412580ae0134499814d068600ac113816b00260b5c3db80090022382401780cd024a136426885170a36147c1db80f10322060a092c04d126605341a1802b044e05ac00982d70f6e00240088e09005e0884066858f088e0494034851b0a3e053c1db80f1030705ec20285ea829b00ac113816b00261be4386804d05ae0b2c49982930f6e00240088e09005e0884066860506d60dbc0348057023205342ae858f0992053c049818301e21f5c0bd88290bd5060e004857b009620bc0bb882120f600820a6c23303060532119c06d001203c411987d70bfa1354414814b058f17ac0bd42338a2e1334049815702fa1a2c4a4817191fa303c516416b82d61c340268933005608840088e09019a00240b8834308de1364410855d1982163c0108119012641ea0b8c02b0df2013416b82cb052600240088e09005e0efc2a58171033b20a459a4171804201b438680090bd611d434584770f1e1e344a487d311fa147c50a8a2c82d7015c01586f9009a24cc14980090022382401781190e1a1edc0368dfd02a6052c0b8816b14b505c60048605099a1f5c2fe88290f1e17ac23a416b80120e1c2378463104217b40108dd71b921a2a092c4d1135a111c21c8702809b00240088e090056088406689c10ec6310c09282db02d601342da84d106ea08cc80c404d80ae00240088e0913820494066804d02e20eaa026c5170a0a0464049800900223824015802f00da27040b5869901be03cc0bb882100420134555869118ad05ae008812505b60b8c0048e09019a2704015802f00da089c110855d02aa33042c78069023205ac009819d0756039406f907d0c462084010868f0fc506760158009002238241108cc1024a03344e0817082d700240088e0900560884660812505b6055403480cd1382021c0b5817192061dd20b5c0cd02d60eaa092c02b0012004470487630c8e1c0406689c1005e089c110811f015e0494034804101ca06742c78443087e135c28d8170833b00240088e090ec6191c06689c1015e00ac110811f00d20394113812500821c04017848909b2145c28d843d02e30ed423a8f490bd500be1138221005e44bc877804108d63ce422c82d7163500ae0088e09001200ac04c87b719c624ca04cc9c102560b82015c0111c120024015809901bb270405782e08133026401580111c1203343db829312661c2c1a284d10a3e27e475c819c813300ac0088fc701ba377c7048c3d0e0a3fdc88887b70c9a02bc3ba402b813200ac06ec44708721c1a015c01101323f1c015409980223824066800909aa136428d89d50ccd00ae03481a3002201a470480cd0f6e19046ee802b0073152c2d1402b8912136428d86668023004416a800905a6270401580cd025602bc08f81710b4e377c3838039082e3efc21c84d8807347442358b628057004416a800919c2129c16989c10c9e05c42d38b0d0072317c8e840118132037401582290cbe0044511823380ae2d92008c02b0cbe2c9438682e30012338425282290c9e007404c830b002208cc8ff876f0072317a119c11901260814010401180560264114864f003a010c8e880111619032e114805908b900ae04c80090056270432682d10196141419585a70e160d141a584111fca44a405c85f10c0e236a065c00900562704168864d01961c2c00887088197002401589c101ba02641858345082202e401082330d0a15741fb806d14b60f1c2df8b691f1d02e61928323002500ae06680dd01320024499842100561c0416f805701722d9420b846b18bd00ae015882900560c941918041071e0024066842112660f7c40c8465058e0b7c11086f701960ee41d58bb501e50ee600484cb0fad032e06680090d3203cc1d580cb00d2112426687d6858f00ac0638325071e24cc06680dd058e1c1c43d805901961a64077c0f30755031e411859a80570e3c00480cd084224cc8e880b90e3e3304063804102ea41340658b0f00560b1c38340c784da13bc59287068173037404c854b144224cc06680c70d320eac05c8175061203ba1c7c009019a108449980dd01320c2c3a286fd0b4e) (q (ReplayFast.packedGroup 6 0x2b2021c07b00c6013400880430a2e0754052802118f628fc1898a43072202b64598a4c812b19a41a7407b801206dc008803915ba018c02b81190e1e0024564807b004227940368a3115e6298a03dc057023200e441483bb1461018e01c80630ce201ec0568ad3012a147c51840ad80f6018c3388043005a01b4026801100ae449c08c80ad155a04c45638a8b229223847d040ad80c623d43384099809a28a203dc0630ce2002402b88290232013c54e8d9f1481018e1df831300f6254c6288063015a02cc0088099026102ce189807b12a6314403180ad002204c4434801100c604c401c831300f6254c62880ad07ae01244cc831300f6254c6288063015a004409883d7143d02b60088131009e013401c892f0c022774965800912d6289a031c31300c601ea04cc009144230cc51d407b809e1fec01c804d002220047a08c5723be0d84049406392a22f7c02783130ff600e402680110fbe1f840a082ef00c624bc4838a9912f22a8454b91f30dda15ac1ff90110002027a031c95117be1f8417787df02820b8c48d89531a120c4c03182931e6a0a9451780d50a8a1842031c7fb0072013400882b7252e298c5328a6114b625b431a818510d21bb452b8425072200fc4ba8c00809b01340318a4900c60044162802100724aec02b811900f60044026813100720b140108063238a0c4c526922910021bb44b4855d12a625442128fe5120a2f7c48d83570fc23e8c37586610282065c25a407b80ae04640278a4100c70e1400480630a162f42031c679125e01b454d804d0022015c1628119004204c44f2404d80121cfc031804d00ae0b1408c818d1481018e026803900ae0f0408c804f14b1013628280091ae900e600f80ff0cf2007c52c4013877e013c01c4011802600244cd8010807314945134011877e013c0088a40806b1c341fb8778805f191c1138fa7129e25f2009c035058a015c08c804f0022296400880570232013c49786010d4a024c513803500da002414982ff00260b8c17a87e3128a24fc62888ad0a760fdc01780c50072261c6b48cb7259500e6004872f12d604bc965402f802224bc300806d00ae1a9408c809300260b8c3f1893f115a14ec1fb82f5006a19346ef8b2e8027004402b8119009e24bc30086a50126289c00482ff052600d40369139054a0a8c06080c50c9a36dc1a683510072251449f88ad0a7a042c16f82db09de088405c802f00d2186c38180130e5a11d44b985cf101e370a01cc03500ae04640278011153624bc0368db90e1a2cba01ac0570232013c0088a9b12f224bc03686a50db20adc00480210b3e279462b895312a231445ef88e90fc60b8c17782f114b20a4c01a860105fe2a5c29e853b0216109c51382db09de00fc197887d11820a940ac80c5022a0cdc070840308aa13a201ac0570232013c008892f0d4a00842cf8c5712a22f7c52c87e305c6007c01a80391b52289a01cc011125e051201ac29301ce02b2017c76f017100ae3db86828027002491f869c80230044015874500261244253806d019a36ac0d88147021600e401780c7161e008476e8ffb11ba0fdc7608950805f004400980cd094e00bc01c80350232024c00984a700da004406681b11b56051c0858173092200ac3a28009009a207401087ff12a223a46ef807b0a8501360088013019a36ac0d881471bbe004400980cd1b560bcc01c80350232024c253806d0362051c00c80870216032c25487b909221ed40048ffb05420fdc2a188ed18a2013428d851f098e1f441d888ff054e17d43518805145101360158009009900e60088013019a06c42538dab028e00640b380cb02e6145c02b8621005e3fdc22084351ff500be0d88dab028e07b2009c02b00123384009861d0026004400489c10c9a0b5c01c8709068a00bc7e38eb6805f004c00489c105ae193401c8709068a102c1fb8ce1005e0a4c085806303a201b401a802b0e8a15742d180c70042385429f8fe90ffd018e009800913820b5c32680390e120d14149851709ae018c4fc40399bbe00ac009811b1271004e004802b00261dec6a140138012004401581251382338400980990072135c26c80b30a2e0372059c0b30b3500e61b7803900d1037628d8009005e00d44e0802b0992168c20585f308e21d5c1db40d189aa135c1b785a281330024670801100560494017806d0026270414982870c9a0cdc01a89f90a3e018c06881190126026406e82210dfe01a420f836f0be61344594855d0eb20e1c3a28021093604643ff895312a234a41838c51110a23a411f8a6109d214f4319895f01c204dc14b40dd8c9a0b743848b7f068a1342017c02f163103462cd89a501671fbc660822105b9026601a800913820a4c52d40638012270428f82930165004e0048011005604943268ce1006a004c0a8815301a2052c16e81fd01e2089c37f8063099a17f404c4063801200440158125138200d42f989a908e2145c28d83b700821da4163401380120044015812500260d1437f8fc709b1004e0158759001200d4008802b024a1934031851f01e2145c6708709005e01b44e082cb25721d1401085eb1c2a004c3fc8157023205f43ff817112ad004e264814f0be605ec238801281331d642f5817b1271018e01580090fae01363c087d8806b00ac0088009094a3384026803500c6047c0924063894a) (ReplayFast.packedGroup 6 0xfdc5b7802b0e15032e477880f1b8d00d600280b315d6002c386804d005a383c827806d159a36e449f88ad024e14f40858759006a0a1c4a488fd128a314446c8ad71bbe1c9c51a8a67019e3fdc16d802b064a032c56f87c321e61ab45488d851545032e0028ab3159a28d40938cab1522293c79d843081671c9458f88251c5a02cc39282fb0eb200b40aa83010496091429590cf0c9a324487840b38e4a209417d8759188e1fd47ed8f2d09fa10e485840a58f86059201acb6f006a198a026c0050eb2002c41680a5009a2f8406389a301660cec52740c7800a2b7a052c005014a031c4808ade818f00140528759105a47e456f802d0c8e119c0bc81b3182609b47d9897d06962c32052c0050eb220b42ca800b0cfa029450080b3091a293c51a80b98da60114291900281671654002802d00da05bc5598a9115ae126c1c886ab0c5a23ac15740a5800a1d6441685950016021c2ec89a7090e4d6440c87b3014a187c31280b30172062c29788f100ca136428a8eef14e502e63ac882d0bb220643d987af26b2269c0c480f701f637fc6ef8dfd009e10441d540b3810e148c079818b264623c40a183ab08220e7423a40a58eb220b42ec935910321ebc0d187b30b2e121c4d380870b2a002c2c780a502a6053c0a481550cbe02cc38184750e1a02e463c839d01dd02e62ae80948167001424385d9105a4d642cb875910321ebc0d1858f014a05243d9815505be054c04486f90f421e6c0d081f9054e299a052c759005a169421c8dfc812b00145598a91012a2a8a04cc00514cd025682e8ad68017002c41686410eb21c8c3818099005a465c2438fbf012a3db402083250dad0256002800b0eb21c8c04c86410e0600b402692c50e46190433a86e1062d002e0028a35000a265432087590e461c0c1fb80990ca600b436c800b012a1a9c55180a5017202cc57580ad11da239c46c894907a2464a05cc7590e461904381800b0d8a00b405c40a58d8a00b405280b9886a11841b48416814b14443cf826304820a1402283f307ea0e8c7df400b8c821d643918703210202cc005800515220fdc016806d1566049c24d80a515be32ac2db80ac816702643918759104a465a056c005005a01b4559849b024e2bac707853a814b1f0c18e86af0139002e00286410eb21c8c3819081005a1f14005882515d6383c05288ef04d24b143cf40a58f8a19043ac87230e0620840528f6d0cee0c9433180410962104423491fd09fd029600287c50eb220846668aeb05d20a24185802d00da2a443f18945127e236444f82bd0412026456b86671b0a2a8c8bd8a6681331c8c53b40958e460fa2049c36b06a9023e1ec879e80af24cc309404f8e0a023c381404d905a07841e2404b8c9a4dac80b4049810605e40ba855b26c60eaa021c0830c7a2f9c31c864d025500e6002899514fa2b94089810f07f1009e17982190ef900868bd84431e6a409c8bf8ff721ad007e0028a3480230bdc290400f8722126c58b4009879201ea002c0050012003c2bd8a20801f001451d400980ae04640278a59000b01340da8011027e002400f800500ae2bc408c8021009e003c3528a9f15062fa4036894518a23e8454b8da90071008600281b50012042423e851f01a62bcc02581fb11fe029404a82ab019a248c57480d0800b001450f801f036a004409f800900ae2e4c5e88385023200843f5800f009e167c8344005943e010c0248005003e004409f84df0042009c02b8119133204c48354027836a009a031c02d00d9010e33c8009143e2ee45134005800a010c02b8119009e289a021c06300122ee4021406380ae018c0048c090085018e03183850071018e0028a29002204fc08c88290042007c0da8093000a0124021899900c6255c47e895111422f7c4a9804d06222894144847b1de63abc4b28047146231441c8868909ce1d443a980e303e5018e00889cd027d010e50f8005836a004400480630086042423e851f01a60f5c5da8823000a012c0fd88ff05560334669837e800b034c28f800908fa06d40848011000a0f9479a82a721ae136a021c00915e2018c02b8011027e00b4036801f009a06d408c86a5009e2a7c5418be9128a31447d08a971daa1b4402140638042007c026806306ba01b42d78c5712a6314402b8098814b00240698bb511fe14c4066922081330134010801f06ba01b42d780091ad204645e8804f0a26147c33f406380c6004409f8021036a007c00480570232024c62b895117be2bc407a800f0d4a2fa203dc1030ac214fa031c009073600e2026c057009a06d45168119009e15ec54d404d836a291a01cc0570232013c01c8a408087013c5204039943e03d451d402781260efa009c1a704ed004633c80570022018c08c802700722a84021892f009a2e4c010890713ba349c352801303a9010e01386791481009e02680271486009c2bd8098804f0044031807b004e15ec02186ab07222e4c0108313116628ca021c0270af600245dc8a24804f013402b81190086024c00880630ca604c401c8cb5014a02b40108a470626316451f907b13ca08144a9851b0aba15cc2ba806d05de241425384d106ae0dac07c86610326009c25a40ada24e28fa052c0570232010c008806300f60294016806d015a23847d08a46815b194c0989149148d029603d839100c61aac00880210626))) (q (ReplayFast.packedGroup 6 0x8e002802280e3001403840f9800a3b1a07bc005186100ee002803a81eb001411b40f3800a33ba078c0051cd9032e0029284817b001464d40b3800a2b32053c00515c901ae002883680cb00145754057800a2a42025c005156501260028aa28087001456b402b800a00ac5668aeb154615bc005867100ca16a42d7806d095a010c3a28939186204a42ad8555081a1bfc752909f14cd010e002800b159a2bac551802b00ca19c42d7806d095a16ec2dc85a90ade26540218945127e236444f804914fa30c418882e90132015c085855b0aaa012c2068ea5032601a4099806b03e6096c0b782bc80d721fc13e8117014212fa02bc00514fa05bc15f404b895a156c2598555081a248c75280690192015c14d4049895a01ac05389bd009601247528309096624cc16d40a78c9e198c6ff82290532068c09182df00b244b2024c9bd00963a9418484b312660122035c4ad05260a441f18ea50096156c20693451fee0122025c123009604aa024cbe709de12cc024804080870014566800b0ce216bc03685a900562bac551856f132a2fa43f18a670cee0bbc149829107c6029c7528ad713c20f7412b8043008233a40948cd100910196005867118ae0014551856f12a2255c5ef88fd0fc600b619985fa805700145668aeb154615bc0058671132a1b645598127092603bc8348677005601b401782ef005a019420f840d007e237c56f8e8f009a254c4a882b311b22f7c1e88f8a809b0c8413081bc805f15bc67387e2805b00142b7899514ce0bbc9a2830b100620444a9895711b223f47c5819b0bf20ef422786648057002c05e86708017001436c87fb005a01b4005804d016600bc065802b0d4a1e5c01a8995159a2bac56b8adf1566049c551806b1a0203bc072835701e233e2035c0050ff61e5c01686a500da26545668aeb15ae2b7c5598127154603940778d0115221b4c078919306b603cc47d88f918a22f7c47485bd0fd201ac05640f3800a26542fc8477146a0c6c02288e110660fba078c8d511ae23645c388f9128a16f42fc87e90cc9029629d854102c241da015c02f019600ac059804d00161d6407880050c9a1c0c20883f7003a00b40368aeb15ae2b7c55980ad014a383c316849b11da239c0278a01110a25241438f5c81e30264016806d009a02cc01780cb018e00d4002892315d62acc7078a35000a2b340f58f3515220b8c6e58fa081df0bc411740e58e3245244da88f902b9038e70b849b01523a6444388e70a790386066807f0b6a25ec26b40cb800a299c002802d009a02cc5758e0f00162b5c01a802f0eb201b40658a7d17d20ba44a2893f11b2227c0708a911b0a2a8c0b7830d057a28d4104866722f503860028aeb1c1e03840f58a3481c3001453e8be9127e2b7c3168aa3092a0d22065c005006a1f1401580b3009a1d640168663168e423425880cb0b52208450080e315220e8c84e8485035e038427f859d08ea063c96092ed080e01a47fb815681c700143ac802f0056198c258802d009a02cc5758e0f15be002c56b8acd132a00d403680e505e20bbc0778aa3092a01f438c80e281df00140598aeb005a01b4005804d006a2b5c70787590056198c25887c501ca0b8c14989c112060a92072c00505261f8c4a288d901de007a065c0050eb200ac33184b10526127c016804d01662bac707802f15be002c56b80350f8a01b406588211402007c0708a9101ca1f8c4a288d901df36145518021230103960028acd05c60bc41778f351546039438c807c81cb00144ca809f089618b45668aa3092a038c33285f901fa23ea071c62d0d564dfc6bf828b096903861d185111a89032e016806d11de032c1138f7705c61c1c08587e307ee23cc29f4057a3fa007a01ac005149d00be0158759005a1f0c01a86631f4e015c5a3915501c200ba02bc02b0eb200d433186471f4e04bc3e18057013a3bf4070c6bb03d23eca047c6930229015e002802b006a3e9c3ac8663025e191c3e180b3009a00b481a8a050d7237dc3c883a114023efc855893300ae20844a58b65086a023c59c816d03ea1ab41d2852d018a36fa04ec09d0d3900d6015812f0eb2191c38287c3005a00d473e826b035a019c8558fd11af90296002802d15d629f470780ad11e62fa201ac0050c8e318c527402b809a00b4394802b006a1f0c052878b129e24d473e827a806b00ac38680b3009a002c016806d006a00145758ad715be383c559816f0c5a037624d904e806b0014015870d016601340058759005a01b400f8aeb15ae29f456f803505d218b449f889f02de0d241868a4f092a026415e8aa322f607ac1048666806b345c6dc8a74805f191c017402b800a0adc6ef81330e4e1c34059804d001600b403686d9159a2bac56b8db91c1e251449f894918a222b447e802b006a18ac316863115be03745598127015a14f407086b915223a6423d88c681c300143ac804d024e2acc3e18d490d390376002800b15ae1d646ef8727005a00ac01a862d15be1f0c3158b47093e1e2c017c02f18ce0102015c02d00da124424d8cf101a2026414985ef00561eea068c00520c900d600280b315d600b4036800b0e1a01345668db9127e22b44a288d91c1e2b5c3938ddf0eb2413c14380350f8a127c3c78a671fee032c4108a0101a208a437b86f90d5a11d455183a308a1034616f810b0a82) (q (ReplayFast.packedGroup 6 0x29c01286710e261c4431780b312be009c02581090926221447d8953197a392c24e87fe804f194c07980070cee002425c870d0132008e0ab87c71a760a4c1f087bb032e060c32480690256019c01380c51262011c04040038d72000a003c6530012029c01280f30e261c4400380990ce202cc2dc85bb0b5e00e4053862f12be0c4404b80c7000a3e644a98951110a18ec450891b0932040c10782110045040e15e8cb905ce0c3a04bc671021202cc2d781570b7216ec2d486530f8e025c49183ad09fe028c3b080eb003d028e1d687c713721aec01a409782ae1f1c1f08311097202cc4af87bb0c92024c04084ff018a0eac08581b122aa095c0f981bd0222075c44b8d8f114222a49b940938f8e055c3dd864907c24bb449881b5130e065c0c18f2d05ca01a2003c0a70ca603cc01280090072001a047c0c11089011e0bc81670081001e33887130e2218bc38680470422336c00383190166257c24a89cd12a2255c45088fd057a0b0c17187f90aba025c2fd40478632011c3a6874f0dbe336c4af8499092e094410a803f021a0b9c34a40478166257c837880904a2255c01f88fd1c9500e615b80fa8013194c0798049004a1c3400480390ca6011c00f807581a60262023c67103161fe417180e509b2135403a86770622011a03ace63086e3bbc1e781b5268e381c0a38d52808f062c072806d0206042c88188028073062c01c4031814e031c00281d926e9002632980f30092009438680090062011c12b8041009219dc00f80991a760bdc1498c711982090c03740478cee007c02491d1013234ec17b829318e2176c80040318062194c0798049001219dc05980250ce2029c38987110c5e1c340518047014e16bc3ff895111d20ff403a867712be14ec29f8093094606040474093814e0ff422585af0ffe44f44a8847911d2246c02b853b0a7e1bbc248849b0216082402581332222078416f87b712660e7c04940a38062028c0244111830205fc2c940a38ca603cc00486770166009433885af014e1c4c4af870d008e305c21640478aba00e669d80988063029c01286710e9e1d3432980f30092002433b8713019602cc33885af12be1c34401895711fa026469d855d0859002605980250ce200c4012867106220adc05985af0ca603cc05387130e2218bc4af870d114223a411980090dca08dc01c855d0a6e1fe417182c0801300943388311016616bc4af80a70e221c4c119880712a6246c47488a10ca603cc317870d0dde08d410782110aba1594004807b0ff2011c19b811105760ae40f980990146112c796805703a209c2119c8e9114216bc3a6874f0dbe1b741198565008e07cc08885430f560b0a01cc53d007241ba11bc7ab0a720b0a11ac6ef0a760844250800884671d343a786dd0a7e0444087859281471c44389809f008e18bc15e82bf0dca083c108811107920ab40f9835907120d02018c9511755009632980f3104a00940898048804b02cc031855f0ca6125405380f3104a1c4c388862f12be00c43a287670ebe1d9401280c70082012c67885e9093e2d4c33b80fb061623ac97a87ad110a4dfc486865706b622944768c271b5e116c1e48383116d00c641280310b5234f408440318166018c2af8495104a1c4c388862f12be1c34018804b19e20f7c40d833f0cee0c9c119916511f23932018c2350131009605980630abe029c38987110c5e137408487670eca010401880630936029c4af88d711d223ac1198ced097a3c2c143867701460094085819307b500c63b38765008202cc031855f0936029c389862f09ba04244af88e111f2038c018865719f24bd446a8287115a14ec785810b00720f6c0c98e4b07f100e633b828f007100c63af80c700c6137408488e11baa0e5424d84e30b7a24343a2862f12be00c4343423580c6126c41287130e2218bc26e81090166257c386917722421fd4024855d05c60bdc33b823311f21fcc07d82c8846723a411983ff0a7508ce47488eb1e160a3c1e4422f8ee60c74231811f0d5e218426741fd8f8616ac40e41fb91d20bac496828d07f202920fcc569092a153a0fac4951e7a3dfa052c7ab014903be2ba80ee809f198c027414d829a07aa0a1c7c70285006629a8018803714d400d41ed8a6a12da0f0c5350835075629a841683a314d420e406d8ab201b20dbc55300d906d62aa806c836348bc036412b825601b2090c12100d906be2a3806c833b1614036419b8b1201b20cbc58d00d9063e2a6806c823b0474036418d8a9201b2091c12300d904a6094806c8317161c0364189881201b20c1c58b00d905e62f0806c82ef174403641758b9a01b20b9c5cb00d905c62c1806c82df1604036416d8afe01b20b5c57d00d905a6209806c82cf17740364165882a01b20aec40d00d9020e041806c82af12b403640e5894e01b205bc57301c9022604483cc8067158c05b4003800600ca0aac70f174d054e363842e82a310a41b3414f892a09ca0a6c523090500a601484c48297148c1be406780ce339205fc6b9017d026e322809a828b19041b641438c92459a0a0c7b1070104fe323876c826f1d7c2a841338b323b8a097c6450f29049e32582ec824b1f1c39e411f8c7e08d208dc55700d904662ad806c800b00147504113800a149a084c005024d040e002824e81ff00141a440fb800a05ba040c0050101) (ReplayFast.packedGroup 6 0xfa428380350d8e040c08691fd25e618da050c8250225024600380430c1e026405380390ce2018c02a8011000e010c05980490abe125406386350e1a00d40e6867b06ae4bd202ac007008618fc01c86710f861c3404886af1cca04dc3af8673063a02842318054814307143cf81f1034902460038043007219c4386811f0c7e1f0c3578e65026e1d7c33981c703d20c7411782650f3e01561e58e468073001c021870d0072026402a8091038e399202ac00700720264386804300aa1ecc491863f0d5e21d43394091800e004405380d7009200e404c81110cee010c31f870d0d5e19cc1ab80e7014224dc025849319f2024446a40e7808602cc4af870d0aba15bc03293470ff20a7c1888e6501ce071c450893712a2308c0254111800e026401c80d70092010c059870d052639940e38117022215742b78d3b00c9045e2498937009504460038043007218fc38686af0ce60d5c04c8e65038e0a4c06b80490022029c25e88d5126e0424048cbaf10de1b6c3ff40558072001c021870d00a7047c04c403981ae01243fd8011000e010c05980a712be1c340638005006a00e4029813500aa019403587170e2a15bc363811704ae0a043d2809108ee0b8c18387e30b7225240888d34822f02cc02487fb000a029c0638135008600e402a806502721b1c2b7806b08ae0a0c116811705c604ca09cc0430d8e043208bc7fb022d04ce06589f0822f026414989e881231b1c3d284570f3a09d413782dd05b2048c3db8c9502a501560ab863502721b1c08680550b52011c6d6828112a2246c0488117032e060c3f780690396086433541178ff201b488883f706d210d437789330f3e082413a82e08123063409587f90c86085c88840558d8e043402a81230256190c1b4867302a6110c0db40558d8e06d408c819703060da420c91a900d21184141840e80a7001c00880d7006a00e400280c70092029c33b86350ff6010c059895f0e1a04cc58587dd12a625444ac863b110a228448d885300a60b8c11f82e70ff202640cb8183039a01a43358055041239a2029c31909320af415f820f047208441288215112e248444080910e420cd4029817f022d039e3ee870d0aba10cc2b887f905c6039c15e4039814e031c01c8048827344343fa8183222104d6025810923d504ce032856f01ed043632283d48207190c1b9867281cf08e402a40d7800e010c052c01f013204f401a40278d8e009a008c011003d028649b8108804f073462486510cf5009609583aa8023009c0248287000e010c053870d01f60a2c1468099027a034c00880650e2e1c541f48057004a19c403580a522f60282052c37b22c619bc0e78248814302cc4af804b021231640778953013e31447728214804b015c03280b312be018c050804b021203bc04f83f9042a009405640a181a6406c3288ea8810b182401a405d896213e402e8626804f1ea41438007008602cc053895f0e1a009c042867101420194052855d0866157c2b881570ff2079c063800500aa032c11c82e302ae3e644a888a112361bbc1fb806d02160b0433b82f70131029600380a100ca02143388027050e010c05980a70196029446a8baf1f32200c06385af02ae079a052c099266a0bdc07d40a1810a009c003870d0fba01ac059856f0ce20a1c02180990142001406589f1006a0b8c07340a1823e18fc3578e6510c2319c0e384810a1e391a042c0fb000e02cc042809900c6257c053855f050e010c15b828b051a02847be80c1219600d2050c71711aa2364456894520120c0c1fc887d01490216003804300ca028404c4027800e010c01380650132021433880a181ae03ea042c0270132001c02580b319520194084804b0f5602cc38680fb1a7602142ae8fb1129a23da042cc5109c2113c46c8d3b0aba12f4485833902a101365d78bf30099015602a822a804f042402580b3014e257c38b871501de015409d809f11a621e42b780ef12be0a3400080c319da308446b838b072623e49a840258b6e3b9200dc3f7036d001e0038098803320043a781028013060c0344007800e19dc32980f30e1a34ec2ae82f7004a002401380cb09720a1c15182a5030e0214083845f014201a40c1801b00320312083c77d09de004a050c28d05160a1c15282a30ce202cc4af8243038627a40628257066e091c050810386422fe40f940a192a6236499a4085810a004c0374027804a032c00480a10926012c0128671004e001406380070cee029c32980f30e261c44059870d020616e4404895312a2226c684891b021a42fc15a8c010d56037c1c38057006a007c04c8511008a041c69d89a11e6e13da086c671016616e424b8499000a031c053895f03ba094410a803f112615c412c8b61089a060489e41038926012c24b84990c5e00e438980b312be040c2dd880912a2246c08681dd042a04e2086c0b30b7620244a9889b02b242fc15a86ab01be015c01a801f0a22011476b41038072257c15891b70926125c388862f180233643558659073222dc45c88c304fa06ac200820d16c2219448f40a1804a19c401380c7014e18bc442895301963e6201cc0b30b5e125471c4027800e00240538025004e02cc24a862f1e06157c24a86710b5e1c4c388862f12be12fc44288ed1e1604d409d8883092a221447689530a763c2c36e80a1022a057c40440278012)))) (q (q (ReplayFast.packedGroup 6 0x19241d681251fae1d8402380eb09fd0066065849100aa0124249804b02c61f1c3d5867100860634059895f0b52028c4a881a100321d1413e8211006a1aec0928923012602042f380c501ea069415281b905c6198441582bc814716a424880550092124c02581630f8e010c603891b0146000c07a89d10cc21aa40dc81a5075a04943a484fe834b248c06282a6814706342d4849100aa0124249804b0102024c78b89230232028c1fb8fc8812f03e404b80990ce2315c4a9888501f6007c0678034812f02640c681090ce2029c02180f900aa0124059895f034a008c4a880cb01f619dc00c886f110a23544518e1d012e075c10582bc834b042401180fb11d5033e14982f7054a44dc15180cf03063ab2011c15702c6008c17b8b130246376a029c18300a5068e7ed819703063cb462641a1819620020c9c6e7057906362ff809883171aec0d041898132437401a4177825205dc0da418782ae05cc27a4181803e3c6401a417f82ee0102074cb0f01d105e60ab81b68073020c01c4171904a358c3af80d90d763074477822305024e5206cc7c3104a2f8406c8d6280ef01dc3aa416f82ba01b4097c12f025224e20b6c6bb03c616820b3c4d91dde01b209ec4a50f8a14042ea813c80ab015404c41638f8e0f820afc293047a13c441d414d962634ea0a3c2a903864de4154413d9a4640546a240df894a460202ac01f00aa034c01a917f029a094c09e815319821364777804b0cee037c18691770ce2051c48b91a100d9037e06f814722ee19c20a9c2fd22f9051e00f813d006a094c2c8917f029a034c02a804301660424025805718ae25444508677028e3cd496e917d0f6e248c66087f709b21fe43c5877b06861c9434e8030828f0b8c7968d8f0b32042c26c836f12460a9c0df83aa827b0bdc7f041398b6207ca09bc169036d04ce0ae8708826315a4493412f8246047c6ff812a823f0594326870282370c7c3a981df0405045e4f08afd19ad044e3258d5082070ebc08141118f6e193409582de821b440403640b18a1a02c2081c4650e610286323876b014103a6074870281e71c0c0d180e982ba01a2058c5d30161035e06b8d8e81bb037402540e78f8e03a401e84f8814305a4381409d8c7e319a047c09d03de259c0418007036d02360b48175036d01be28688b480a705740db40118ad2004201cc12b036900462df8306800f05b40b8806880030264029808d000e1c3414980a101e600040b681711fee01a40e782a280031c34003808d00a60284079806300ca0a4c06580a70ce20044024895f00021244249804b02e6079c0da81b7018e00147cc895312a234245ef9009060609440c98daf02561aa41b440018e1a001c0468053014203cc1498039000203041548295039e040c0834039814e1c34003808d00a60284032871701e6018c14980cb0ce20adc008804912be0b8c7fb848b00de023c5ac8733089200e406380050106062474689f102560a2c2bc82e1036a0c0c5fd809b9122095c109408f80c6032c33880a706ee10dc1b8808f0256071c0978b771cca076c35480c7000a328a047c29300c60b84036811b0f6a020c5fd81c7241901be7fb848b00c619c410482cf007210dc036811b0f6a020c0bb8175038e06b47534039814e2d6422480c7000a0fdc31a869b1f3100063868007011a014c050806501e6018c06580a70ce20044024895f011e15e4255806f041200e45ac8733018e001404186351d1a3e640008951066e246c07386ef07ee01b201cc0a700c601bc14980cb0136039c2778bf723a22fec01c40e7852604ac0e382a28137018c338895f066e190c1a3834506860004624806d1d1a0d9409480c70d5e08c2037c29300c6032c338895f05b201bc16f91d1013604ac19b80011d1a031c3578b5906862622047c70d000e023402980a101e60a4c031808f01ce0b6403782df23a2026c081c123025601a40c4848b06e21122073c08f0e1a001c0468053014203cc149820901ce39945ac81a7020e048c5b3812a81cf014c03180650196029c33880110092257c073408f8e1a001c04680530142019403180f30526032c0538671002201244af808f039e0954732820901cf031c00286351d1a3e644f8828b051a254c4a882f111b2246c18184c30dde23040fb83fb1ebd02860b78d3a80a7023402980650b2e001a047c24104fe27a2029c035011e19c4098870d0142014c00240a182621c34029808f002201242b48495011a0adc05380c70ce21c5c4af80cb13e220041788951060621f40fd408f811a001c098870d078a02646258034811b0264003808d0bfe03ca046c677061a03ec0088049000e029c4af870d014239940638635006a1b1c62485ff1896043433d87b50f6e190c032835705d2039c031882d10da15a424a823b01fe22142d488d511461d0440c84c3057e023404740e780ca0ba405380c70c6a0c3433880051f3232640fa895312a2157407888a102e60afc06bc10b036902860e68034802302640088055806a04f400f4039976e046a008c0070e1a3ee4079400f8212015c007804a800f029c02a80c70c6a00e433880630022001c02180b30e1a024405080650ac6035c0258109093621bc443893f115e239c5f487e31f4214f404c867705c6015c0858293020e058a06bc0390ce2001c04880550e1a12943e28043003e) (q (ReplayFast.packedGroup 6 0x16e041806d019e057402d408182e605e201ec09900a608a432f864f1fee1c9c09940258132020c1498125007a0314012407b81321aec78c80bf1bbe0332020c0990f8e1aec09281131246031402080810549010635d80c90f461e6c141804100f50326081848e807b1f1c075803d23fa1d844dc408b8e061c14275815d02d2022c8cb40bb82ea05fa057c119036e05246fe40a1890a1d6c3cf408f8276487200cc6af01ee1d5c2948d89062e39f47db801910b21682020c0991bbe1f1c3ab86470d763f5c6338113024a3f4c02084b1019203b2042c099023e248c381815d0e0a023c0348085043e02bc154408f823e04741128120802b1d5c35d8647011e1ec405087030e0a047c77e816d002a079473e8041050615b40d885e30c3206d203fc0990eae039403f8ddf0e5203540cd84d91f8a199c1a18e7d002901fe04c81070eae191c3818705023e3bf4491816d002a01fc0f280bb1cf9041e04c81570f8e1d5c32385ef0ace050c09281650d760d9413d41018d820e9c09384b1125503de04c863f10c1033604c848d0a46182402284d307ea111403d40bf8132123435c8523008a005c83980bf074203340628100819b1d8489f804080b302641bc80d30a3a3b6c26d80cd032a016414a40f5813220b424686d30a46005c022815b07ea0d0c26981b3140e1dda079d18f013103a62b780b281b336e43ef85691535033e0bb808d008102f6416875f0f8607f430588188173282c3ff402d82ae1f1c28684f3007a00b200dcbdf12361f7c374855d003502b624680b8805f00bc02440a98eae13aa051c001000a032c9144097833606740344055905a04f2015c7570c8e3e9c38180552102062a004c0090055024e00480ac8123002407b408580123a52040c00919a501ae004806a80cb0024032407b80121d0a039c71b06a5015602a879a80c30a043064055a1021c0a017c0090ce202cc0328109005d014e0918ddf025d00de416875f00161ae4291848d04ce1e8c3cd81b3049a323c30f402d82e6055c27c4029902a1ae400187610281004e25084a3048e08741fc801300f5003e0ab8047026e06d40948040801b000c3da892880130264004800b001a031c0048063005203ec02a8049001e209c059855f092a029c31a92f5006a0d5c39a847e801f00240058043001a031c316800900c6015402485ff0166157c00784950002018402b8029006a03fc46a84bf01822094890801f0a2201144d08f42801b002400585ff0012209400681710069004e2d68138801f0024005800900c617fc009802901f6007c053802d018e18d4042800e805b00242ff802901b1004e00980348053014c00f40138bfe002408480130016010c063862d0bfe02cc004806300aa01242af8495003e257c05380530cee03ec07f830d047623dc01640138bfe0024031801f008601cc02b80450f861b0483980130ed2191c01b813f0d3e32bc04383a1034a49ec0148fb722561c1421d81d48027012c2ff80b30012018c02a80490abe1254084801f008601cc02b80450d8241cc07c80130cee03ec96688eb25ea0e1c47c83571f2e414a009c2f705260d7c15282a3018a004c1008a01200101ce059800900c60154024855f0096042400f8d01018e20941e980d880a718a4004402985ee0024149823d00c601543e18647166600dc0af81ed03a5003689082f705262f2458992730292041a004c099001200345f18034801b00340048725031a015404c8029016619c402480430b5e157c5d5849519b62544474862b017a3aec29d4029801a063402a80b30ce2012433b855f092a185417b829312a623645a4400d801200a402a8053001a026200cc757003100363208725001a051436289c502ba497c9a384ed010100a6014809880a70024392809300121c9409791110cbe020c029807317f6089c088920480e7444416e822101021fe2029c725025e444404881190442059453640298196010c33880090e4a06340148073018e19dc3168035003e025c0c1815d0ff20b8c029880319b62544248810c80a716a4084815700a5025e0d187251e5a4d1c0cb80690506054c0e49223054619ac06287b721a605944e281fe8127060c0ae816f1ff6020a048c053036a02060cb806880e71c9409782f71a761df40cb8183267900a60048725031a1d5c32380a1166e047c382815d12463cb49a38197035e063c07480f3043e090c10d83290552010406292c1032205ea004c0990012183c39a8035039a31243db801f053a0a9a00cc7c70bbd002600480f900aa063405980490086157c24a86710b5e257c065880319b6254c4a8895711b203f447488fd097e220478587f3033100263388019000a031c02180f9014e063402a8091001201540248671031a02cc0d0803512a625444ab8905123623f40c2801f013212644af80cf0cee082c108846d04fa2e0433088cd0d560d8c25d83b30051002604c8055031a19c404880a701f2006406380050ce201540d0895312a200d4442891b050e03ec0c282f7019e082416f812308be05340a38008804702cc4af804b021204d403993751d1e02a44a9895111b2314448d8e1d1da606143748395033e06a200cc09900aa012404b849300961f1c248804301f2029c0c680910ce2008c0b186770032315c4a98905003e000c07a89d10cc200d435481b9034a) (ReplayFast.packedGroup 6 0x18c24f867705d2004402487e1092a03fc49f4011800a0154007c065000a002c00080a700c6031c05985630026194c007804b0212126c8a488e111f23e8402b801f00b2012406c89b520a60e5c4a283ff11b2054467c400f806a019400280630016029c00080b30022003c06c894511b201240098563019e3b9c7be8357018204f439b810c802701944af800500c602cc2b180c70016029c31a800100861f7c4a289471292236448e88fd0cb6004c024849500fa005c025860320a603f44674017803e00d403280050016000406380430166004c024807d00ae1b4c03180a709ba005c2d4800f093e1f14288804500ba0074064903b040e049c3c48b471dad005e032895f0c6a04c4146828b092a158c3ef8947123a196c4a488fd127e22b44a28d09136a053c1ff8247116e10ac1cc874b03be1a32009c065000a002c0008063018e02cc2b187df128a3144008804b1f42007c02b81330069004601a800500c6002c05380010166003c06d8021003d003e032895f018e158c3ef8947123a196c49f88ad113e18d433b80fb01fe0ba41869175057a043c1058211041e004a002c065000a009c02485690ce2005c05140058ce2031c007804b0046009c024849300a6029c000800500ca257c31a804901b60adc33880cb034248a474689510aee15e41458bdf12361f8437582e305de082401f809b13d1003e03280110ce2031c0ab8023001e029c00080050c6a009c02480cb2452006c07440278022008c0138034804719dc0478017802204e401a4011806a01944af8031008601c40258671004616fc0248569011600240638d0100ae123401982b70c5a1b4c00b80111f8602e417182ef05e2254c4a8870d0e3204ec07888e92282220c785810b015603cc08a8159065d005e3a2801f00ca01c40258671004616fc0638043006201242b48d0100ae1b4c04580090066036c0568017008a047c29180cb010e052c1a18ddf1bfe315c80380a1018a25640be8279023a214c468403180e2008c01980c7008600d406d8671006204bc00f403180ca257c02585bf093602cc05b85631d1e03bc01883150ea64df44f88c5512ae0bbc3328eca8063019424d8e8f0ac616fc05b80312292238447c89511f424e142298fb0806301944af871b085a00fc02688f6804700d400f80c7006600c4029800100e2012c02180490ce2001483180570da6029c011848d01b602b400b80450a46052c06680cb0342021c0ba84710686321c3cf8959200e00e413c885302fa032404b83348047012c02484930c5a008a029c007001100c6338803300e2012c00f804300b601d404180b300ce015c029803080e3007c01a806512be01c401980db018e010c3168671025e0124065801b0102170c2e08073010a0c6c05389511f3101ce0328049008618b402b803b0d56046c0e081f3111a01cc98b869680e7257c032871b00e64024178894503ea241414581bb1705021606d812f0a1a12343698017008a047c1fa8127073e377c182813f020902064af8065009216cc62b401b80ca031c0b98157000e029c00080051f32006c4a84071806a0194059803301b619c40658021009200242b78001000a48a2010c02101bd00ce01a801f00ca257c05780490ce219dc18882e9018e010c31680330096124c07d80ff00e203c449f85c70b8a228c4a98d1720120af446e807304b607ca019c065015e012401985f70cee023c17480c7008618b433884dd0a1a03ec0fa815702e6034402b86ab0236034c040855d01222fa43a8893f07e2227c0b08d8e810301940b981570a1a19dc0468081036a0fb40b2810b030e13dc8fe91750f5e03ac064870d12720212069c0650cee0ba462b906912a2157445080d681a312343698017008a0fd41a18305190e06da057c677011e00cc00f80a980ea04b409785190222451c09584d70caa04d2019c677011e031c00480330069023e03286710002001483a4033803e01944af86770ce202cc019831105d2010c316813300ae1aac08b80a90096042460f839118aa41ac07789510d021eac38d808f1d4502a6032813301ca19dc33880df020e15740108eef012241a43db87450b5202ba045c0650ce2029c0028d2680bf32f419640478c7e1abc09c8723000e01ac054400f8e4619047ab813900a6001c045800f008e046421c80d0804f033c363802700be212c06a810c800f001c06980db00a60e34003409785c603b2033c067012e03940b3413f9ff6031204cc1810131009e0138098827b11fc04c40df81be0262070c0e101310086010809882732f8c04c4137853a026209ad17d013104ce0f58098825f197404c412d84a60262062c0c5013104ae491809882532ddc04c41278bca0262091d02701310486096809880cf019c04c411f9e32026208ec2a50131044697d8098821b458c04c4107a2f60262081cfe1013103ce5fb809881ab035404c40ed85460262073c2ab0131036e149809881a70bcc04c40cf839a0262064c1bf013102fe04c83c50f6220b414980d325f6451c44c8785254e28044098bee811702640ab806b052619040298f57011619b402386ff023100f604c81cd01b603ca003c0070079016e04c816b01ca4bea01ec0990526014c01e805a8107026406980e50a3a32cc26b819b033a0dac0349163038604ac033406d8d7605cc0ab850d01cd))) (q (q (ReplayFast.packedGroup 5 0x1944af8003001e012433880070b92012a003c065019619c4006800f0092000c2b48005002a41ec3ef92290b5225143a285d711b2001a00ac065000a1f1c0658671001a003c02480030ad2010c33e870d00021c3c323875707ce005401d85c10b863b9c46a88d9175e25144008be90fc601dc33b82e304ae198c02784b101e64744058801e802b01940248c5703f22542006c06512be003c02480030ad2010c002867d0166002400080f90fbe00544f28945127e19c462888ad001a012c08480dd0126038c05a8ed2801b0194001800f0012000402180b313ca19c400a8057000a003400f401580ca012405980d918522cf2003c03b1dcd000e00f800300c6003c00b804b004200ec0658015000e00d200ac0650196012424986710086029c00080f9003a15dc2bc80151f46251449f88d9110a2ebc260828d0036218a00ac95f0092124c04f803f10ee006c4a9895111b225bc06184c0800f0194031804b0ce2001433e86d9000e19dc07d82e9002a1c348ba8d1720d641d40b0893f0b8a01dc44f825b0579005600380050eae1aec00a806101750086001800500f600d200ec06512be03e405380490926010c03c922920f625143a7874d0b8e03f40e0401b8ce2017c0d0401981f219dc07d8f3d0a05005e001800500da00d2001c06500c6003c02480b3001215bc03c893f12922ebc47e80130006007a009c065009202cc2b7867100960424198802e80070194007800900c60124059856f00f224fc5d780a700d619c402180050f8e055c001803b034205543a280350d52044c0128040801f02940074011808e0062007c01f001e018c005800101f2004406d80bf006a01940598db9129223f44a28c51120a158c02181330246008402b81b9009604243308d911ba9004600880350a32001400780370ebe1f0c03a86bb084604b40708a6f09ad004601a8065001e018c0598563001603e400080050ebe1aec211813301f60374283812501c1003e01a8065000a1aec096800f00b602a40978111000203e4143812b0aba01bc06e400f80ca19c4002813300d6003c06d81030042032c1718109040a1c340158000801f019409980b3000a19dc174800f12a22f7c2818ba900fd003e3388677062201ac0598005183e012c6b98040800b007c01a8065002601240078011018e001400580a70c6a000401e86c7019e0a1c09b80e701e20b8c793400f80ca00140318011001e031c0058001002601242b48095006a03d400f4013803e019400280630022012c24d800f018e002c0538635000202fc07f80350cee24fc09682e90fce1574088401180ca0014007882d018e002c05386350002) (ReplayFast.packedGroup 3 0x1abc31f802d003d0026003800500061abc31f848d005214241d38101229d001e0328003001e012400280b3001215bc00087df128a314400387c30ebe0c741c3800b00960424769400b800a001c001875f001e1abc31f8929024a04a40958936800f0194007800900020124059856f0fbe24fc5d78671000e019400280030d5e01ac007800900020124059856f0fbe24fc5d7894911fa004c3e3863f0016022404e8e470bbe0c743d1833d03e20142005c065000a000c007800900020124059856f0fbe24fc5d7894911fa004c338863f1832001e3a281a0800701940078049000a000c24a800d000e002c4808018800f)) (q (ReplayFast.packedGroup 2 0x6032800b0002029c065800f0092002402584930ce219dc07d82e91a2e41d44a2893f110a227c0c9400b8016001400880028017000c00286af01ee001c31f8b95013201a2004c0650ce2001400186af0c7e003c02487c7001204a425880cb001612542b48c6510021d1418e81250241002e00380050006) (ReplayFast.packedGroup 1 0xa000c31f86af000e02f40328003000a1abc31f800f009219c4004804b092600042b485bf1df5000600180050d5e18fc00080db0311)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  intro h27 h28 h32 h44 h58 h59 h61 h64 h91 h120 h122 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u92 := (R u28 Z1375 28)
  have u26 := (R u32 (R u28 (R u27 Z1376 27) 28) 32)
  have u20 := (R u32 (R u28 (R u27 Z1380 27) 28) 32)
  have u12 := (R u32 (R u28 (R u27 Z1381 27) 28) 32)
  have u60 := (R u32 (R u28 (R u27 Z1382 27) 28) 32)
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1000,Z3998,Z1000,Z1000⟩,(R Z1874 u5 5),(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u71 Z309 71),Z3445,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u120 Z1196 120),Z4089,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u120 Z2040 120),Z2606⟩,⟨⟨Z575,Z3775,Z575,Z575⟩,(R Z1528 u96 96),Z2250,Z2745⟩,⟨⟨(R u32 Z755 32),Z3921,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1743,Z2358,(R u120 Z2890 120)⟩⟩,⟨⟨⟨Z35,(R Z3263 u125 125),Z35,Z35⟩,⟨Z1039,(R (R Z4016 u12 12) u26 26),Z1039,Z1039⟩,(R u6 Z1909 6),Z2483⟩,⟨⟨(R u1 Z373 1),Z3591,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1312,Z4118,Z1312,Z1312⟩,(R u57 Z2081 57),Z2643⟩,⟨⟨Z613,Z3810,Z613,Z613⟩,(R u27 Z1553 27),Z2266,(R Z2779 u56 56)⟩,⟨⟨(R u1 Z811 1),Z3939,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1775,Z2378,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3321,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u70 Z1086 70),(R Z4037 u20 20),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u70 Z1947 70),(R u121 Z2519 121)⟩,⟨⟨Z421,Z3661,Z421,Z421⟩,⟨(R Z1452 u61 61),(R Z4137 u60 60),(R Z1452 u61 61),(R Z1452 u61 61)⟩,(R (R Z2141 u44 44) u58 58),Z2683⟩,⟨⟨(R u6 Z653 6),Z3874,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1661,(R Z2301 u61 61),Z2797⟩,⟨⟨Z875,Z3960,Z875,Z875⟩,(R Z1820 u44 44),Z2396,(R u121 Z3028 121)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3376,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u7 Z1130 7),(R Z4056 u26 26),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u71 Z1988 71),(R Z2566 u58 58)⟩,⟨⟨(R u27 Z490 27),Z3718,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R Z1480 u125 125),Z4156,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R (R Z2191 u44 44) u59 59),Z2706⟩,⟨⟨(R u7 Z701 7),Z3901,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1707,Z2331,(R u120 Z2838 120)⟩,⟨⟨Z925,Z3978,Z925,Z925⟩,Z1839,Z2421,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z3237 u59 59) u61 61),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1004,Z4002,Z1004,Z1004⟩,Z1883,Z2466⟩,⟨⟨(R u71 Z313 71),Z3488,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4105,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u120 Z2049 120),(R Z2618 u59 59)⟩,⟨⟨(R Z579 u92 92),Z3782,(R Z579 u92 92),(R Z579 u92 92)⟩,(R Z1533 u96 96),Z2254,(R Z2751 u125 125)⟩,⟨⟨Z778,Z3925,Z778,Z778⟩,Z1747,Z2362,(R u120 Z2894 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R u120 Z3295 120),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1048,(R Z4022 u12 12),Z1048,Z1048⟩,(R u6 Z1918 6),Z2487⟩,⟨⟨(R u1 Z382 1),Z3615,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1320 u122 122),Z4123,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u121 Z2098 121),Z2647⟩,⟨⟨Z622,Z3830,Z622,Z622⟩,(R (R Z1582 u91 91) u96 96),Z2270,(R u120 Z2783 120)⟩,⟨⟨(R u65 Z826 65),(R Z3944 u12 12),(R u65 Z826 65),(R u65 Z826 65)⟩,Z1783,Z2382,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z189,Z3328,Z189,Z189⟩,⟨(R u70 Z1095 70),(R Z4041 u20 20),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1952,(R u121 Z2528 121)⟩,⟨⟨Z453,Z3670,Z453,Z453⟩,⟨Z1457,Z4141,Z1457,Z1457⟩,Z2154,Z2687⟩,⟨⟨(R u70 Z668 70),Z3878,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u65 Z1676 65),Z2306,Z2818⟩,⟨⟨Z882,Z3964,Z882,Z882⟩,(R Z1825 u44 44),Z2404,(R Z3050 u91 91)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3384,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u71 Z1146 71),(R Z4061 u26 26),(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u71 Z1997 71),Z2574⟩,⟨⟨Z504,Z3733,Z504,Z504⟩,⟨(R u32 Z1485 32),Z4161,(R u32 Z1485 32),(R u32 Z1485 32)⟩,(R Z2196 u59 59),(R Z2721 u61 61)⟩,⟨⟨(R u71 Z717 71),(R Z3905 u20 20),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1720,Z2335,Z2843⟩,⟨⟨(R Z945 u91 91),(R Z3982 u20 20),(R Z945 u91 91),(R Z945 u91 91)⟩,Z1843,Z2427,(R (R Z3184 u58 58) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3254,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1022,Z4006,Z1022,Z1022⟩,Z1890,Z2471⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3517,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u57 Z1235 57),(R Z4110 u60 60),(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2064,Z2624⟩,⟨⟨Z596,Z3789,Z596,Z596⟩,(R u32 Z1538 32),Z2258,Z2759⟩,⟨⟨(R Z791 u96 96),Z3929,(R Z791 u96 96),(R Z791 u96 96)⟩,Z1754,Z2367,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3302,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1055 u69 69),(R Z4026 u12 12),(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u6 Z1924 6),(R u57 Z2496 57)⟩,⟨⟨(R u65 Z402 65),Z3633,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u27 Z1334 27),Z4127,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u121 Z2106 121),Z2675⟩,⟨⟨(R Z630 u69 69),Z3839,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u32 Z1590 32),Z2274,Z2787⟩,⟨⟨(R u65 Z834 65),(R Z3948 u26 26),(R u65 Z834 65),(R u65 Z834 65)⟩,Z1794,Z2386,(R u121 Z2937 121)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3337,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u70 Z1102 70),(R Z4046 u20 20),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u7 Z1967 7),Z2537⟩,⟨⟨Z460,Z3692,Z460,Z460⟩,⟨Z1465,Z4146,Z1465,Z1465⟩,(R Z2164 u122 122),(R u120 Z2691 120)⟩,⟨⟨(R u70 Z676 70),Z3882,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u65 Z1684 65),Z2317,Z2823⟩,⟨⟨Z892,Z3968,Z892,Z892⟩,Z1829,Z2412,Z3095⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3390,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u71 Z1153 71),Z4080,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z2003 71),Z2586⟩,⟨⟨(R Z524 u91 91),Z3746,(R Z524 u91 91),(R Z524 u91 91)⟩,(R u32 Z1497 32),Z2203,Z2727⟩,⟨⟨(R u71 Z726 71),Z3911,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1725,Z2342,Z2847⟩,⟨⟨Z978,Z3988,Z978,Z978⟩,Z1849,Z2432,Z3204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z3258 u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1032,Z4012,Z1032,Z1032⟩,(R Z1901 u69 69),Z2475⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3550,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u121 Z1260 121),Z4114,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u57 Z2074 57),Z2638⟩,⟨⟨Z607,Z3801,Z607,Z607⟩,(R u27 Z1547 27),Z2262,Z2770⟩,⟨⟨(R u1 Z800 1),Z3935,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1768,Z2372,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3317,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u6 Z1067 6),(R Z4031 u12 12),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u70 Z1940 70),(R u57 Z2503 57)⟩,⟨⟨(R u65 Z409 65),Z3651,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1436,Z4132,Z1436,Z1436⟩,Z2117,(R u120 Z2679 120)⟩,⟨⟨(R u6 Z644 6),Z3861,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u1 Z1644 1),Z2294,(R u120 Z2792 120)⟩,⟨⟨Z845,Z3956,Z845,Z845⟩,Z1798,Z2390,(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3353,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u7 Z1122 7),(R Z4052 u26 26),(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1974 7),Z2554⟩,⟨⟨Z469,Z3710,Z469,Z469⟩,⟨(R Z1476 u125 125),Z4151,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2168 u122 122),Z2700⟩,⟨⟨Z686,Z3886,Z686,Z686⟩,Z1696,(R Z2327 u125 125),(R u120 Z2834 120)⟩,⟨⟨Z897,(R Z3974 u60 60),Z897,Z897⟩,Z1833,Z2416,(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3417,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1163,Z4084,Z1163,Z1163⟩,Z2016,(R Z2592 u122 122)⟩,⟨⟨Z562,Z3759,Z562,Z562⟩,Z1516,Z2219,Z2736⟩,⟨⟨(R u71 Z732 71),Z3917,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1733,Z2348,(R u120 Z2886 120)⟩,⟨⟨Z990,Z3994,Z990,Z990⟩,Z1860,(R (R Z2456 u44 44) u64 64),(R (R Z3209 u122 122) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1001 u92 92),Z3999,(R Z1001 u92 92),(R Z1001 u92 92)⟩,(R Z1875 u5 5),Z2462⟩,⟨⟨(R u71 Z310 71),Z3446,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u120 Z1202 120),Z4102,(R u120 Z1202 120),(R u120 Z1202 120)⟩,Z2042,Z2610⟩,⟨⟨(R Z576 u92 92),Z3776,(R Z576 u92 92),(R Z576 u92 92)⟩,(R Z1529 u96 96),Z2251,(R Z2747 u125 125)⟩,⟨⟨Z766,Z3922,Z766,Z766⟩,Z1744,Z2359,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3291,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z1041,(R Z4018 u12 12),Z1041,Z1041⟩,(R u6 Z1912 6),Z2484⟩,⟨⟨(R u1 Z376 1),Z3593,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R (R Z1317 u92 92) u122 122),(R Z4120 u60 60),(R (R Z1317 u92 92) u122 122),(R (R Z1317 u92 92) u122 122)⟩,(R u57 Z2083 57),Z2644⟩,⟨⟨Z616,Z3817,Z616,Z616⟩,Z1575,Z2267,(R u120 Z2780 120)⟩,⟨⟨Z814,Z3941,Z814,Z814⟩,Z1777,Z2379,(R u120 Z2910 120)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3323,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u70 Z1089 70),(R Z4038 u20 20),(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u70 Z1949 70),(R u121 Z2522 121)⟩,⟨⟨(R (R Z442 u12 12) u26 26),Z3663,(R (R Z442 u12 12) u26 26),(R (R Z442 u12 12) u26 26)⟩,⟨(R Z1454 u61 61),Z4138,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R Z2142 u58 58),(R u120 Z2684 120)⟩,⟨⟨(R u70 Z661 70),Z3875,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u65 Z1670 65),(R Z2302 u61 61),Z2804⟩,⟨⟨Z876,Z3961,Z876,Z876⟩,Z1822,Z2398,(R u121 Z3036 121)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3378,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u71 Z1139 71),(R Z4057 u26 26),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u71 Z1991 71),(R Z2567 u58 58)⟩,⟨⟨(R u27 Z493 27),Z3719,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨Z1481,Z4157,Z1481,Z1481⟩,(R (R Z2193 u44 44) u59 59),Z2707⟩,⟨⟨(R u7 Z704 7),Z3902,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1710,Z2332,(R u120 Z2839 120)⟩,⟨⟨Z928,(R Z3979 u12 12),Z928,Z928⟩,Z1840,Z2422,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3243,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z1013,Z4003,Z1013,Z1013⟩,Z1884,Z2467⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3489,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4106,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u120 Z2051 120),(R Z2619 u59 59)⟩,⟨⟨Z580,Z3784,Z580,Z580⟩,Z1534,Z2255,(R Z2752 u125 125)⟩,⟨⟨(R Z786 u96 96),Z3926,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1748,Z2363,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3296,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1051 u69 69),(R Z4023 u12 12),(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u6 Z1920 6),Z2488⟩,⟨⟨(R u1 Z385 1),Z3619,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R (R Z1321 u92 92) u122 122),Z4124,(R (R Z1321 u92 92) u122 122),(R (R Z1321 u92 92) u122 122)⟩,(R u121 Z2100 121),Z2650⟩,⟨⟨Z625,Z3833,Z625,Z625⟩,(R (R Z1583 u91 91) u96 96),Z2271,Z2784⟩,⟨⟨(R u65 Z828 65),(R Z3945 u20 20),(R u65 Z828 65),(R u65 Z828 65)⟩,Z1784,Z2383,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z190,Z3331,Z190,Z190⟩,⟨(R u70 Z1097 70),(R Z4042 u20 20),(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1958,(R u121 Z2529 121)⟩,⟨⟨Z454,Z3689,Z454,Z454⟩,⟨Z1459,Z4142,Z1459,Z1459⟩,Z2156,Z2688⟩,⟨⟨(R u70 Z670 70),Z3879,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u65 Z1679 65),Z2307,Z2819⟩,⟨⟨Z884,Z3965,Z884,Z884⟩,Z1826,Z2409,Z3083⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3385,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u71 Z1148 71),(R Z4062 u26 26),(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1999 71),Z2577⟩,⟨⟨Z507,Z3735,Z507,Z507⟩,⟨Z1490,(R Z4165 u60 60),Z1490,Z1490⟩,Z2198,(R Z2722 u61 61)⟩,⟨⟨(R u71 Z720 71),(R Z3906 u20 20),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1721,Z2337,Z2844⟩,⟨⟨(R Z948 u91 91),(R Z3983 u26 26),(R Z948 u91 91),(R Z948 u91 91)⟩,Z1846,Z2429,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3255,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1025 u5 5),(R Z4009 u60 60),(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1892,Z2472⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3521,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u121 Z1249 121),Z4111,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u57 Z2067 57),Z2625⟩,⟨⟨Z599,Z3791,Z599,Z599⟩,(R u32 (R u27 Z1541 27) 32),Z2259,Z2760⟩,⟨⟨Z792,Z3930,Z792,Z792⟩,Z1757,Z2368,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u120 Z3304 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1056 u69 69),(R Z4027 u12 12),(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u6 Z1925 6),(R u57 Z2497 57)⟩,⟨⟨(R u65 Z403 65),Z3635,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u27 Z1339 27),(R Z4129 u60 60),(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u121 Z2107 121),Z2676⟩,⟨⟨Z633,Z3840,Z633,Z633⟩,(R u32 (R u28 Z1599 28) 32),Z2275,Z2788⟩,⟨⟨(R u65 Z835 65),Z3951,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1795,Z2387,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3339,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u70 Z1103 70),(R Z4047 u20 20),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u7 Z1968 7),Z2541⟩,⟨⟨Z463,Z3696,Z463,Z463⟩,⟨Z1466,Z4147,Z1466,Z1466⟩,Z2165,(R u120 Z2692 120)⟩,⟨⟨(R u70 Z677 70),Z3883,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u65 Z1685 65),(R Z2323 u125 125),Z2824⟩,⟨⟨Z894,Z3969,Z894,Z894⟩,Z1830,Z2413,(R Z3099 u122 122)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3412,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u71 Z1155 71),Z4081,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z2004 71),(R Z2588 u122 122)⟩,⟨⟨(R Z525 u91 91),Z3756,(R Z525 u91 91),(R Z525 u91 91)⟩,Z1512,Z2214,Z2729⟩,⟨⟨(R u71 Z727 71),Z3912,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1727,Z2343,Z2849⟩,⟨⟨Z981,Z3991,Z981,Z981⟩,Z1850,Z2433,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z3259 u125 125),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1034,Z4013,Z1034,Z1034⟩,(R Z1902 u69 69),Z2477⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3575,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u121 Z1261 121),Z4115,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u57 Z2076 57),Z2639⟩,⟨⟨Z609,Z3803,Z609,Z609⟩,Z1549,Z2263,Z2771⟩,⟨⟨(R u1 Z804 1),Z3936,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1769,Z2374,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3318,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u6 Z1074 6),(R (R Z4032 u20 20) u26 26),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u70 Z1941 70),(R u57 Z2505 57)⟩,⟨⟨(R u65 Z411 65),Z3653,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1445,Z4133,Z1445,Z1445⟩,Z2122,(R u120 Z2680 120)⟩,⟨⟨(R u6 Z647 6),Z3866,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u1 Z1647 1),(R Z2297 u61 61),(R u120 Z2793 120)⟩,⟨⟨(R (R Z866 u20 20) u26 26),Z3957,(R (R Z866 u20 20) u26 26),(R (R Z866 u20 20) u26 26)⟩,Z1799,Z2392,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3372,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u7 Z1126 7),(R Z4053 u26 26),(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u7 Z1976 7),(R Z2562 u58 58)⟩,⟨⟨Z472,Z3712,Z472,Z472⟩,⟨(R Z1477 u125 125),Z4152,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R Z2169 u122 122),Z2701⟩,⟨⟨(R u7 Z688 7),Z3895,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1701,(R Z2328 u125 125),(R u120 Z2835 120)⟩,⟨⟨Z898,Z3975,Z898,Z898⟩,Z1836,Z2418,(R (R Z3104 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3425,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1186 u20 20) u56 56),Z4085,(R (R Z1186 u20 20) u56 56),(R (R Z1186 u20 20) u56 56)⟩,Z2022,(R Z2593 u122 122)⟩,⟨⟨Z566,Z3760,Z566,Z566⟩,Z1517,Z2220,Z2738⟩,⟨⟨Z735,Z3918,Z735,Z735⟩,Z1736,Z2351,(R u120 Z2887 120)⟩,⟨⟨Z993,Z3995,Z993,Z993⟩,Z1864,(R (R Z2458 u44 44) u64 64),Z3211⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z3235 u61 61) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z1002 u92 92),Z4000,(R Z1002 u92 92),(R Z1002 u92 92)⟩,Z1880,Z2463⟩,⟨⟨(R u71 Z311 71),Z3481,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z1210 u96 96),Z4103,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u120 Z2043 120),(R Z2615 u59 59)⟩,⟨⟨(R Z577 u92 92),Z3778,(R Z577 u92 92),(R Z577 u92 92)⟩,(R Z1530 u96 96),Z2252,(R Z2748 u125 125)⟩,⟨⟨Z769,Z3923,Z769,Z769⟩,Z1745,Z2360,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u120 Z3292 120),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z1043,(R Z4020 u12 12),Z1043,Z1043⟩,(R u6 Z1914 6),Z2485⟩,⟨⟨(R u1 Z377 1),Z3596,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1318 u92 92) u122 122),Z4121,(R (R Z1318 u92 92) u122 122),(R (R Z1318 u92 92) u122 122)⟩,(R u121 Z2093 121),Z2645⟩,⟨⟨Z618,Z3823,Z618,Z618⟩,Z1576,Z2268,(R u120 Z2781 120)⟩,⟨⟨(R u65 Z821 65),Z3942,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1778,Z2380,(R u120 Z2911 120)⟩⟩,⟨⟨⟨Z187,Z3325,Z187,Z187⟩,⟨(R u70 Z1091 70),(R Z4039 u20 20),(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u70 Z1950 70),(R u121 Z2523 121)⟩,⟨⟨Z450,Z3665,Z450,Z450⟩,⟨Z1455,Z4139,Z1455,Z1455⟩,(R (R Z2143 u44 44) u58 58),(R u120 Z2685 120)⟩,⟨⟨(R u70 Z664 70),Z3876,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u65 Z1673 65),Z2303,Z2806⟩,⟨⟨Z878,Z3962,Z878,Z878⟩,(R Z1823 u44 44),Z2399,(R u121 Z3037 121)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3380,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u71 Z1142 71),(R Z4058 u26 26),(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u71 Z1993 71),Z2570⟩,⟨⟨(R Z496 u12 12),Z3721,(R Z496 u12 12),(R Z496 u12 12)⟩,⟨(R u32 Z1483 32),(R Z4159 u60 60),(R u32 Z1483 32),(R u32 Z1483 32)⟩,(R (R Z2194 u44 44) u59 59),Z2710⟩,⟨⟨(R u7 Z706 7),(R Z3903 u12 12),(R u7 Z706 7),(R u7 Z706 7)⟩,Z1715,Z2333,(R u120 Z2840 120)⟩,⟨⟨Z931,(R Z3980 u12 12),Z931,Z931⟩,Z1841,Z2424,(R (R Z3182 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3244,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1017,Z4004,Z1017,Z1017⟩,Z1886,Z2469⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3491,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4107,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u120 Z2054 120),(R Z2620 u59 59)⟩,⟨⟨Z583,Z3786,Z583,Z583⟩,(R u32 (R u27 Z1535 27) 32),Z2256,Z2753⟩,⟨⟨(R Z789 u96 96),Z3927,(R Z789 u96 96),(R Z789 u96 96)⟩,Z1749,Z2365,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R u120 Z3298 120),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z1053 u69 69),(R Z4024 u12 12),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u6 Z1921 6),(R u57 Z2490 57)⟩,⟨⟨(R u65 Z396 65),Z3620,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u28 (R u27 Z1325 27) 28),Z4125,(R u28 (R u27 Z1325 27) 28),(R u28 (R u27 Z1325 27) 28)⟩,(R u121 Z2102 121),(R (R (R Z2673 u20 20) u56 56) u60 60)⟩,⟨⟨(R Z627 u69 69),Z3835,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1584 u96 96),Z2272,Z2785⟩,⟨⟨(R u65 Z830 65),(R Z3946 u20 20),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1786,Z2384,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3333,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u70 Z1099 70),(R Z4043 u20 20),(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u7 Z1962 7),(R u121 Z2531 121)⟩,⟨⟨Z457,Z3690,Z457,Z457⟩,⟨Z1460,(R Z4144 u60 60),Z1460,Z1460⟩,Z2158,Z2689⟩,⟨⟨(R u70 Z673 70),Z3880,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u65 Z1681 65),Z2311,Z2820⟩,⟨⟨Z886,Z3966,Z886,Z886⟩,Z1827,Z2410,Z3084⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3386,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u71 Z1150 71),Z4078,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z2000 71),Z2579⟩,⟨⟨Z513,Z3737,Z513,Z513⟩,⟨Z1491,(R Z4166 u60 60),Z1491,Z1491⟩,Z2201,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z721 71),(R Z3907 u26 26),(R u71 Z721 71),(R u71 Z721 71)⟩,Z1722,Z2340,Z2845⟩,⟨⟨(R Z949 u91 91),(R Z3984 u26 26),(R Z949 u91 91),(R Z949 u91 91)⟩,Z1847,Z2430,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3256,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1027 u5 5),(R Z4010 u60 60),(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1895,Z2473⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3524,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u121 Z1251 121),Z4112,(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u57 Z2070 57),Z2630⟩,⟨⟨(R Z601 u5 5),Z3792,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u32 Z1543 32),Z2260,Z2761⟩,⟨⟨(R u1 Z795 1),(R Z3933 u60 60),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1760,Z2369,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u120 Z3307 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1057,(R (R Z4029 u12 12) u60 60),Z1057,Z1057⟩,(R u70 Z1935 70),(R u57 Z2499 57)⟩,⟨⟨(R u65 Z405 65),Z3641,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4130,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u121 Z2109 121),Z2677⟩,⟨⟨(R u6 Z638 6),Z3841,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R u32 Z1611 32) u64 64),Z2276,(R u120 Z2790 120)⟩,⟨⟨(R u65 Z837 65),Z3952,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1796,Z2388,(R u121 Z2942 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3341,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1105,(R Z4049 u26 26),Z1105,Z1105⟩,(R u7 Z1971 7),Z2547⟩,⟨⟨Z466,Z3707,Z466,Z466⟩,⟨Z1468,Z4148,Z1468,Z1468⟩,(R Z2166 u122 122),Z2693⟩,⟨⟨(R u70 Z679 70),Z3884,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1687,(R Z2325 u125 125),(R Z2829 u56 56)⟩,⟨⟨Z895,Z3970,Z895,Z895⟩,Z1831,Z2414,(R (R Z3100 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3413,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u71 Z1156 71),Z4082,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z2005,(R Z2589 u122 122)⟩,⟨⟨(R Z526 u91 91),Z3757,(R Z526 u91 91),(R Z526 u91 91)⟩,Z1513,Z2217,Z2730⟩,⟨⟨(R u71 Z729 71),Z3915,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1730,Z2345,Z2850⟩,⟨⟨Z983,Z3992,Z983,Z983⟩,Z1851,Z2434,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z3260 u125 125),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1035,Z4014,Z1035,Z1035⟩,(R Z1904 u69 69),Z2479⟩,⟨⟨Z368,Z3579,Z368,Z368⟩,⟨(R Z1263 u91 91),Z4116,(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u57 Z2078 57),Z2641⟩,⟨⟨Z610,Z3806,Z610,Z610⟩,Z1550,Z2264,(R Z2776 u56 56)⟩,⟨⟨(R u1 Z806 1),Z3937,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1773,Z2376,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3319,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u6 Z1076 6),(R Z4034 u20 20),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u70 Z1944 70),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z412 65),Z3656,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1450 u61 61),Z4134,(R Z1450 u61 61),(R Z1450 u61 61)⟩,(R (R Z2138 u44 44) u58 58),Z2681⟩,⟨⟨(R u6 Z650 6),Z3868,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u1 Z1653 1),(R Z2299 u61 61),(R u120 Z2794 120)⟩,⟨⟨Z872,Z3958,Z872,Z872⟩,Z1800,Z2393,(R u121 Z3026 121)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3373,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R u7 Z1127 7),(R Z4054 u26 26),(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1977 7),(R Z2563 u58 58)⟩,⟨⟨Z473,Z3713,Z473,Z473⟩,⟨(R Z1478 u125 125),Z4153,(R Z1478 u125 125),(R Z1478 u125 125)⟩,Z2170,Z2703⟩,⟨⟨(R u7 Z697 7),Z3896,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1704,Z2329,(R u120 Z2836 120)⟩,⟨⟨(R u27 Z913 27),Z3976,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1837,Z2419,Z3158⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3441,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1190,(R Z4087 u60 60),Z1190,Z1190⟩,(R Z2034 u56 56),Z2594⟩,⟨⟨Z568,Z3762,Z568,Z568⟩,Z1525,Z2221,Z2739⟩,⟨⟨Z739,Z3919,Z739,Z739⟩,Z1741,Z2356,(R u120 Z2888 120)⟩,⟨⟨(R Z998 u92 92),Z3996,(R Z998 u92 92),(R Z998 u92 92)⟩,Z1866,(R Z2459 u64 64),Z3231⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3236 u59 59) u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1003 u92 92),Z4001,(R Z1003 u92 92),(R Z1003 u92 92)⟩,Z1881,Z2464⟩,⟨⟨(R u71 Z312 71),Z3486,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1216,Z4104,Z1216,Z1216⟩,(R u120 Z2045 120),(R Z2616 u59 59)⟩,⟨⟨(R Z578 u92 92),Z3780,(R Z578 u92 92),(R Z578 u92 92)⟩,(R Z1531 u96 96),Z2253,(R Z2750 u125 125)⟩,⟨⟨Z772,Z3924,Z772,Z772⟩,Z1746,Z2361,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3293,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z1045,(R Z4021 u12 12),Z1045,Z1045⟩,(R u6 Z1915 6),Z2486⟩,⟨⟨(R u1 Z379 1),Z3613,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1319 u92 92) u122 122),Z4122,(R (R Z1319 u92 92) u122 122),(R (R Z1319 u92 92) u122 122)⟩,(R u121 Z2096 121),Z2646⟩,⟨⟨Z619,Z3824,Z619,Z619⟩,(R (R Z1581 u91 91) u96 96),Z2269,(R u120 Z2782 120)⟩,⟨⟨(R u65 Z824 65),(R Z3943 u12 12),(R u65 Z824 65),(R u65 Z824 65)⟩,Z1780,Z2381,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z188,Z3327,Z188,Z188⟩,⟨(R u70 Z1093 70),(R Z4040 u20 20),(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u70 Z1951 70),(R u121 Z2525 121)⟩,⟨⟨Z451,Z3666,Z451,Z451⟩,⟨Z1456,Z4140,Z1456,Z1456⟩,Z2147,(R u120 Z2686 120)⟩,⟨⟨(R u70 Z667 70),Z3877,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u65 Z1675 65),Z2304,Z2817⟩,⟨⟨Z880,Z3963,Z880,Z880⟩,(R Z1824 u44 44),Z2401,(R u121 Z3039 121)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3382,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u71 Z1144 71),(R (R Z4060 u26 26) u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u71 Z1994 71),Z2573⟩,⟨⟨Z501,Z3722,Z501,Z501⟩,⟨(R u32 Z1484 32),Z4160,(R u32 Z1484 32),(R u32 Z1484 32)⟩,(R (R Z2195 u44 44) u59 59),Z2713⟩,⟨⟨(R u71 Z714 71),(R Z3904 u12 12),(R u71 Z714 71),(R u71 Z714 71)⟩,Z1716,Z2334,(R u120 Z2841 120)⟩,⟨⟨Z937,(R Z3981 u20 20),Z937,Z937⟩,Z1842,Z2425,(R (R Z3183 u58 58) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3247,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1019,Z4005,Z1019,Z1019⟩,Z1889,Z2470⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3495,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u57 Z1234 57),Z4108,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2059,Z2623⟩,⟨⟨Z590,Z3787,Z590,Z590⟩,(R u32 Z1536 32),Z2257,Z2758⟩,⟨⟨(R Z790 u96 96),Z3928,(R Z790 u96 96),(R Z790 u96 96)⟩,Z1752,Z2366,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u120 Z3301 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R Z1054 u69 69),(R Z4025 u12 12),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u6 Z1923 6),(R u57 Z2493 57)⟩,⟨⟨(R u65 Z399 65),Z3625,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u28 (R u27 Z1330 27) 28),Z4126,(R u28 (R u27 Z1330 27) 28),(R u28 (R u27 Z1330 27) 28)⟩,(R u121 Z2104 121),(R u120 Z2674 120)⟩,⟨⟨(R Z628 u69 69),Z3837,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1585 u91 91) u96 96),Z2273,Z2786⟩,⟨⟨(R u65 Z832 65),(R Z3947 u26 26),(R u65 Z832 65),(R u65 Z832 65)⟩,Z1789,Z2385,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3335,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u70 Z1100 70),(R (R Z4045 u20 20) u60 60),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u7 Z1965 7),(R u121 Z2532 121)⟩,⟨⟨Z459,Z3691,Z459,Z459⟩,⟨Z1462,Z4145,Z1462,Z1462⟩,Z2161,(R u120 Z2690 120)⟩,⟨⟨(R u70 Z674 70),Z3881,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u65 Z1682 65),Z2315,Z2821⟩,⟨⟨Z889,Z3967,Z889,Z889⟩,Z1828,Z2411,Z3086⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3388,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u71 Z1152 71),Z4079,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z2002 71),Z2583⟩,⟨⟨(R Z521 u91 91),Z3739,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u32 Z1496 32),Z4167,(R u32 Z1496 32),(R u32 Z1496 32)⟩,Z2202,(R Z2726 u61 61)⟩,⟨⟨(R u71 Z723 71),(R Z3908 u26 26),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1724,Z2341,Z2846⟩,⟨⟨(R Z950 u91 91),Z3987,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1848,Z2431,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3257,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1028 u5 5),Z4011,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1900 u69 69),Z2474⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3545,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u121 Z1252 121),Z4113,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u57 Z2072 57),Z2633⟩,⟨⟨(R Z602 u5 5),Z3794,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u32 Z1544 32),Z2261,Z2762⟩,⟨⟨(R u1 Z798 1),(R Z3934 u60 60),(R u1 Z798 1),(R u1 Z798 1)⟩,Z1763,Z2371,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3313 u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u6 Z1063 6),(R Z4030 u12 12),(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u70 Z1938 70),(R u57 Z2502 57)⟩,⟨⟨(R u65 Z408 65),Z3644,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1428,Z4131,Z1428,Z1428⟩,Z2112,(R u120 Z2678 120)⟩,⟨⟨(R u6 Z641 6),Z3854,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1640,Z2285,(R u120 Z2791 120)⟩,⟨⟨Z840,Z3955,Z840,Z840⟩,Z1797,Z2389,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3352,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1110,(R Z4051 u26 26),Z1110,Z1110⟩,(R u7 Z1973 7),Z2553⟩,⟨⟨Z468,Z3708,Z468,Z468⟩,⟨Z1471,(R Z4150 u60 60),Z1471,Z1471⟩,(R Z2167 u122 122),Z2697⟩,⟨⟨Z682,Z3885,Z682,Z682⟩,Z1693,(R Z2326 u125 125),(R u120 Z2833 120)⟩,⟨⟨Z896,(R Z3973 u60 60),Z896,Z896⟩,Z1832,Z2415,(R (R Z3101 u92 92) u122 122)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3415,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1158,Z4083,Z1158,Z1158⟩,Z2011,(R Z2591 u122 122)⟩,⟨⟨Z560,Z3758,Z560,Z560⟩,Z1514,Z2218,Z2733⟩,⟨⟨(R u71 Z730 71),Z3916,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1731,Z2346,Z2858⟩,⟨⟨Z989,Z3993,Z989,Z989⟩,Z1852,Z2435,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3261 u125 125),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z1037,(R (R Z4015 u12 12) u20 20),Z1037,Z1037⟩,Z1905,Z2482⟩,⟨⟨(R u1 Z370 1),Z3589,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1300,Z4117,Z1300,Z1300⟩,(R u57 Z2080 57),Z2642⟩,⟨⟨Z612,Z3809,Z612,Z612⟩,(R u27 Z1552 27),Z2265,(R Z2777 u56 56)⟩,⟨⟨(R u1 Z809 1),Z3938,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1774,Z2377,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3320,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u6 Z1077 6),(R Z4036 u20 20),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u70 Z1946 70),(R u121 Z2516 121)⟩,⟨⟨Z417,Z3658,Z417,Z417⟩,⟨(R Z1451 u61 61),Z4135,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R (R Z2140 u44 44) u58 58),Z2682⟩,⟨⟨(R u6 Z651 6),Z3873,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u1 Z1659 1),(R Z2300 u61 61),Z2796⟩,⟨⟨Z873,Z3959,Z873,Z873⟩,Z1805,Z2394,(R u121 Z3027 121)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3375,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u7 Z1129 7),(R Z4055 u26 26),(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1978 7),(R Z2565 u58 58)⟩,⟨⟨Z474,Z3716,Z474,Z474⟩,⟨(R Z1479 u125 125),(R Z4155 u60 60),(R Z1479 u125 125),(R Z1479 u125 125)⟩,Z2185,Z2704⟩,⟨⟨(R u7 Z700 7),Z3900,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1705,Z2330,(R u120 Z2837 120)⟩,⟨⟨(R u27 Z916 27),Z3977,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1838,Z2420,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3443,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u120 Z1193 120),Z4088,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R Z2035 u56 56),Z2600⟩,⟨⟨(R Z574 u92 92),Z3763,(R Z574 u92 92),(R Z574 u92 92)⟩,Z1526,Z2222,Z2742⟩,⟨⟨(R u32 Z749 32),Z3920,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1742,Z2357,(R u120 Z2889 120)⟩,⟨⟨(R Z999 u92 92),Z3997,(R Z999 u92 92),(R Z999 u92 92)⟩,Z1869,(R (R Z2460 u44 44) u64 64),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
