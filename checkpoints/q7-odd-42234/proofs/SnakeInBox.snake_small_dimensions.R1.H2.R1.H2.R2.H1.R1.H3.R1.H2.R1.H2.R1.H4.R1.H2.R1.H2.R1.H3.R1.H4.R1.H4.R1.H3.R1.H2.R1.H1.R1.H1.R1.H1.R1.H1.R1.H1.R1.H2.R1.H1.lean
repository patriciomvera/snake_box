import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2474790 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 136905372803273) (lf 286727) (lf 286727)) (node (lf 55528088969251) (lf 3473719) (lf 55528088969251) (lf 55528088969251)) (node (lf 136901614280873) (lf 16644522042) (lf 136901614280873) (lf 136901614280873)) (lf 14027448519)) (node (node (lf 663569) (lf 62129856929895) (lf 663569) (lf 663569)) (node (lf 97318121824393) (lf 3514795) (lf 97318121824393) (lf 97318121824393)) (node (lf 9298010295745849426076) (lf 16913465468) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 1108004270018969750)) (node (node (lf 118209782161559) (lf 16712016089) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228259887) (lf 13422862408) (lf 4228259887) (lf 4228259887)) (lf 55530505150531) (lf 16980353229)) (node (node (lf 6241624093) (lf 3244301) (lf 6241624093) (lf 6241624093)) (node (lf 33538930286613) (lf 102264782405656) (lf 33538930286613) (lf 33538930286613)) (lf 128107668906181) (lf 15772442787))) (node (node (node (lf 172037) (lf 13355938164155175485482) (lf 172037) (lf 172037)) (node (lf 125906229469349) (lf 3309887) (lf 125906229469349) (lf 125906229469349)) (node (lf 34638576115755) (lf 125357748158536) (lf 34638576115755) (lf 34638576115755)) (lf 14027448521)) (node (node (lf 10403111059) (lf 140203773485287) (lf 10403111059) (lf 10403111059)) (node (lf 8560118009301034107016) (lf 3506535) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 106115691372703) (lf 136903762026697)) (node (node (lf 10330428900450345598984) (lf 210015244501054) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 12819226791) (lf 139271) (lf 12819226791) (lf 12819226791)) (lf 125907840344261) (lf 14967070879)) (node (node (lf 6375612447) (lf 3195157) (lf 6375612447) (lf 6375612447)) (node (lf 846776247694688404) (lf 12886278184) (lf 846776247694688404) (lf 846776247694688404)) (lf 113813212455107) (lf 128108474179749))) (node (node (node (lf 40134926082057) (lf 68727060930667) (lf 40134926082057) (lf 40134926082057)) (node (lf 88858040197222780681601030) (lf 3539273) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 855787295844221098) (lf 119861129461846) (lf 855787295844221098) (lf 855787295844221098)) (lf 51132995510293)) (node (node (lf 86321931657363) (lf 1657386792661942320) (lf 86321931657363) (lf 86321931657363)) (node (lf 129205167055019) (lf 3424627) (lf 129205167055019) (lf 129205167055019)) (lf 9371806279240076607646) (lf 12765570287955625000986)) (node (node (lf 7969822190145161560200) (lf 2089201) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106114751766697) (lf 15301927012) (lf 106114751766697) (lf 106114751766697)) (lf 56630687948871) (lf 14967054497)) (node (node (lf 8191210140627843104918) (lf 3211553) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 135802102669479) (lf 116560312827956) (lf 135802102669479) (lf 135802102669479)) (lf 6241755211) (lf 128108608643239))) (node (node (node (lf 647175) (lf 132507057873069) (lf 647175) (lf 647175)) (node (lf 8486322024707362447494) (lf 3359063) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 106115557187757) (lf 131956697071716) (lf 106115557187757) (lf 106115557187757)) (lf 1761367)) (node (node (lf 30238247673875) (lf 16712130791) (lf 30238247673875) (lf 30238247673875)) (node (lf 7315234853) (lf 3408255) (lf 7315234853) (lf 7315234853)) (lf 5570617411) (lf 68725718556749)) (node (node (lf 102815008776339) (lf 3195139) (lf 102815008776339) (lf 102815008776339)) (node (lf 3959840787) (lf 12080783412) (lf 3959840787) (lf 3959840787)) (lf 8486466157489772093574) (lf 6778806339)) (node (node (lf 2886000675) (lf 3244331) (lf 2886000675) (lf 2886000675)) (node (lf 31339638497305) (lf 125356540198966) (lf 31339638497305) (lf 31339638497305)) (lf 15906480325) (lf 132506789404901)))) (node (node (node (node (lf 1204357) (lf 9150666052579048063176) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 3211577) (lf 55528894308389) (lf 55528894308389)) (node (lf 136902151184537) (lf 14228652116) (lf 136902151184537) (lf 136902151184537)) (lf 14966972619)) (node (node (lf 1712273) (lf 62129856897071) (lf 1712273) (lf 1712273)) (node (lf 128104447402121) (lf 3309923) (lf 128104447402121) (lf 128104447402121)) (lf 69823216705591) (lf 119311441764553)) (node (node (lf 118209782210711) (lf 1121531562716496056) (lf 118209782210711) (lf 118209782210711)) (node (lf 7449468971) (lf 14362386518) (lf 7449468971) (lf 7449468971)) (lf 55531042054213) (lf 9298154428528259072156)) (node (node (lf 12684861595) (lf 3162383) (lf 12684861595) (lf 12684861595)) (node (lf 11363446580124630417428) (lf 117657945423896) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 8560226109437932765320) (lf 55531981545509))) (node (node (node (lf 1220741) (lf 130307900137643) (lf 1220741) (lf 1220741)) (node (lf 8412526037914533249156) (lf 3195205) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 11584825526706189451290) (lf 16644636744) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 6107603027)) (node (node (lf 1220629) (lf 140203773485231) (lf 1220629) (lf 1220629)) (node (lf 58827831894059) (lf 3441003) (lf 58827831894059) (lf 58827831894059)) (lf 105015911309487) (lf 14564270233)) (node (node (lf 101715094462613) (lf 17114718399) (lf 101715094462613) (lf 101715094462613)) (node (lf 1450033) (lf 11275395112) (lf 1450033) (lf 1450033)) (lf 8412634141899923931268) (lf 122610245099727)) (node (node (lf 4228112407) (lf 3277079) (lf 4228112407) (lf 4228112407)) (node (lf 34638441930775) (lf 119858042454056) (lf 34638441930775) (lf 34638441930775)) (lf 129206375243971) (lf 1044961022799544484))) (node (node (node (lf 6198790635083801870468) (lf 59930565189677) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 100616656707747) (lf 3342667) (lf 100616656707747) (lf 100616656707747)) (node (lf 855786745484361882) (lf 131955757547606) (lf 855786745484361882) (lf 855786745484361882)) (lf 12544200348022960848916)) (node (node (lf 117108525670547) (lf 132507192074417) (lf 117108525670547) (lf 117108525670547)) (node (lf 1053944579064430763) (lf 3449251) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12953575585) (lf 122610379350219)) (node (node (lf 32437673615379) (lf 2072825) (lf 32437673615379) (lf 32437673615379)) (node (lf 8855301943827497320592) (lf 15704580202) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 118210990497987) (lf 1810649)) (node (node (lf 106113677910169) (lf 3227941) (lf 106113677910169) (lf 106113677910169)) (node (lf 135802505322647) (lf 126455917625396) (lf 135802505322647) (lf 135802505322647)) (lf 7315529805) (lf 135805324288199))) (node (node (node (lf 9961593105864873607174) (lf 139104127639757) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 31338833174565) (lf 3490135) (lf 31338833174565) (lf 31338833174565)) (node (lf 103916399665309) (lf 128658296356966) (lf 103916399665309) (lf 103916399665309)) (lf 1540282755446358086)) (node (node (lf 47832447000599) (lf 17114783959) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992683) (lf 3539327) (lf 12684992683) (lf 12684992683)) (lf 13356277955) (lf 14832853205)) (node (node (lf 837756402579759250) (lf 3326211) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12148170899) (lf 1573009) (lf 12148170899) (lf 12148170899)) (lf 44535120453641) (lf 6913024035)) (node (node (lf 11208532131) (lf 3178801) (lf 11208532131) (lf 11208532131)) (node (lf 101717107974297) (lf 16644489270) (lf 101717107974297) (lf 101717107974297)) (lf 5436465227) (lf 136905372803303)))) (node (node (node (node (lf 1335431) (lf 9150666052579047833768) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 3359035) (lf 95119098552483) (lf 95119098552483)) (node (lf 9150418326558640242840) (lf 15436611686) (lf 9150418326558640242840) (lf 9150418326558640242840)) (lf 16040845519)) (node (node (lf 3422724115) (lf 61030076833839) (lf 3422724115) (lf 3422724115)) (node (lf 128104447385737) (lf 3424613) (lf 128104447385737) (lf 128104447385737)) (lf 69823216672799) (lf 16711885015)) (node (node (lf 7896026205551489900678) (lf 208915598639164) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 91277957943850287122169894) (lf 15704563818) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 97926681115943859833552900) (lf 69825364451407)) (node (node (lf 14832378013) (lf 3293455) (lf 14832378013) (lf 14832378013)) (node (lf 99517816152213) (lf 128653061865496) (lf 99517816152213) (lf 99517816152213)) (lf 1663051) (lf 13134568224772871192612))) (node (node (node (lf 188423) (lf 129207851638955) (lf 188423) (lf 188423)) (node (lf 30239321546787) (lf 3211591) (lf 30239321546787) (lf 30239321546787)) (node (lf 105016045559963) (lf 119860995244116) (lf 105016045559963) (lf 105016045559963)) (lf 5839151171)) (node (node (lf 29139004465171) (lf 9372026984762365821102) (lf 29139004465171) (lf 29139004465171)) (node (lf 10994736881380318609451) (lf 3408241) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 140200551866527) (lf 1794139)) (node (node (lf 119307280507017) (lf 140203773386943) (lf 119307280507017) (lf 119307280507017)) (node (lf 11216124826914795126800) (lf 1572871) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 1630279) (lf 140202699612319)) (node (node (lf 10805829783) (lf 3473689) (lf 10805829783) (lf 10805829783)) (node (lf 11437233557518980268054) (lf 131952670539816) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 129207314800843) (lf 61029808365639))) (node (node (node (lf 630813) (lf 62129722662989) (lf 630813) (lf 630813)) (node (lf 127005875314855) (lf 3211601) (lf 127005875314855) (lf 127005875314855)) (node (lf 68723570860085) (lf 125358956118106) (lf 68723570860085) (lf 68723570860085)) (lf 119311307415701)) (node (node (lf 117110136316053) (lf 811059) (lf 117110136316053) (lf 117110136316053)) (node (lf 3288703019) (lf 3391869) (lf 3288703019) (lf 3288703019)) (lf 12953526433) (lf 122060556427418)) (node (node (lf 10404368998033204142098) (lf 2072769) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3691421747) (lf 2031751) (lf 3691421747) (lf 3691421747)) (lf 127008023060679) (lf 1810593)) (node (node (lf 10805813401) (lf 3309863) (lf 10805813401) (lf 10805813401)) (node (lf 9076653869361651925142) (lf 138550545711156) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 100344827939109294114947140) (lf 135805726941383))) (node (node (node (lf 1695879) (lf 139104127590605) (lf 1695879) (lf 1695879)) (node (lf 10920724719606218145828) (lf 3440987) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 106115557138605) (lf 139653412798566) (lf 106115557138605) (lf 106115557138605)) (lf 12617996332616565440534)) (node (node (lf 84022336846697872777953286) (lf 16577650871) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 15906250925) (lf 10201636888) (lf 15906250925) (lf 15906250925)) (lf 15235342531) (lf 121510733455565)) (node (node (lf 1946378261) (lf 3482023) (lf 1946378261) (lf 1946378261)) (node (lf 12550824099) (lf 15704342545) (lf 12550824099) (lf 12550824099)) (lf 1477224663142154248) (lf 15504023779)) (node (node (lf 11476983971) (lf 3391797) (lf 11476983971) (lf 11476983971)) (node (lf 136902151184567) (lf 109963645616186) (lf 136902151184567) (lf 136902151184567)) (lf 5302214727) (lf 136904835915945)))) (node (node (node (node (lf 1597603) (lf 61030076801067) (lf 1597603) (lf 1597603)) (node (lf 125905692565667) (lf 3522875) (lf 125905692565667) (lf 125905692565667)) (node (lf 34638710399019) (lf 16913006716) (lf 34638710399019) (lf 34638710399019)) (lf 62127843418185)) (node (node (lf 82814444134824463330082835) (lf 132507192090855) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8560118009301034123428) (lf 3359079) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115691405487) (lf 136903762043033)) (node (node (lf 31337759301653) (lf 2089087) (lf 31337759301653) (lf 31337759301653)) (node (lf 16040468655) (lf 2031749) (lf 16040468655) (lf 16040468655)) (lf 117111747289283) (lf 12913148743045081579550)) (node (node (lf 8117414157133615939732) (lf 3424531) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 103915996881045) (lf 139648178307096) (lf 103915996881045) (lf 103915996881045)) (lf 58829979639883) (lf 128108474425509))) (node (node (node (lf 1237127) (lf 1062978719843958954) (lf 1237127) (lf 1237127)) (node (lf 56628540153895) (lf 3408201) (lf 56628540153895) (lf 56628540153895)) (node (lf 105015911276715) (lf 131955623329876) (lf 105015911276715) (lf 105015911276715)) (lf 1744981)) (node (node (lf 46731190542357) (lf 62129722499121) (lf 46731190542357) (lf 46731190542357)) (node (lf 129204227498147) (lf 3506545) (lf 129204227498147) (lf 129204227498147)) (lf 9371810785588751548590) (lf 51133398278219)) (node (node (lf 7969714099905612644488) (lf 17114833089) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030849709) (lf 14227767303) (lf 132503030849709) (lf 132503030849709)) (lf 47834058006599) (lf 1827037)) (node (node (lf 14966579355) (lf 3195163) (lf 14966579355) (lf 14966579355)) (node (lf 101717107957911) (lf 100067638165556) (lf 101717107957911) (lf 101717107957911)) (lf 1053962173398221003) (lf 1612345298024710182))) (node (node (node (lf 1679517) (lf 68726792429645) (lf 1679517) (lf 1679517)) (node (lf 127005875364007) (lf 3424597) (lf 127005875364007) (lf 127005875364007)) (node (lf 68723570810909) (lf 138553095848026) (lf 68723570810909) (lf 68723570810909)) (lf 120960776315028)) (node (node (lf 7822230218758660702340) (lf 2023603) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3288703013) (lf 3506557) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 1810525)) (node (node (lf 120407194837147) (lf 1974465) (lf 120407194837147) (lf 120407194837147)) (node (lf 3959873587) (lf 17046757502) (lf 3959873587) (lf 3959873587)) (lf 127008023109831) (lf 999920078052524192)) (node (node (lf 1335331) (lf 3457321) (lf 1335331) (lf 1335331)) (node (lf 1515577) (lf 109963377180726) (lf 1515577) (lf 1515577)) (lf 15906480331) (lf 8781695141208057757862))) (node (node (node (lf 927837191354318982) (lf 9298240007368015970476) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 10920724719606218129416) (lf 3342685) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 139101174472861) (lf 139653681234026) (lf 139101174472861) (lf 139101174472861)) (lf 122609976533143)) (node (node (lf 100615582834835) (lf 16712130745) (lf 100615582834835) (lf 100615582834835)) (node (lf 8707709976289488486564) (lf 12483338298) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 42336097181763) (lf 139103053766813)) (node (node (lf 4093911069) (lf 3211529) (lf 4093911069) (lf 4093911069)) (node (lf 33538930286643) (lf 16912449553) (lf 33538930286643) (lf 33538930286643)) (lf 128107132035271) (lf 15772475619)) (node (node (lf 15235113123) (lf 3522869) (lf 15235113123) (lf 15235113123)) (node (lf 106115288703145) (lf 125356808634426) (lf 106115288703145) (lf 106115288703145)) (lf 7449731143) (lf 132506789388457))))) (node (node (node (node (node (lf 286739) (lf 136905372803241) (lf 286739) (lf 286739)) (node (lf 55528894275619) (lf 3506487) (lf 55528894275619) (lf 55528894275619)) (node (lf 136901614280857) (lf 138550948364346) (lf 136901614280857) (lf 136901614280857)) (lf 14966989007)) (node (node (lf 1187977) (lf 69826572574827) (lf 1187977) (lf 1187977)) (node (lf 128104984289447) (lf 3162467) (lf 128104984289447) (lf 128104984289447)) (node (lf 9298023808193998979228) (lf 17047683198) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 9076798002144061472918)) (node (node (lf 100615985488019) (lf 16712016057) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449485359) (lf 14227767301) (lf 7449485359) (lf 7449485359)) (lf 55531042021443) (lf 16980353181)) (node (node (lf 85837127663781805736280084) (lf 3260685) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 31339638464533) (lf 12886147096) (lf 31339638464533) (lf 31339638464533)) (lf 128106595131529) (lf 8634112179769926238370))) (node (node (node (lf 303109) (lf 131407546245347) (lf 303109) (lf 303109)) (node (lf 125906229502117) (lf 3350935) (lf 125906229502117) (lf 125906229502117)) (node (lf 34638576115739) (lf 126457259802696) (lf 34638576115739) (lf 34638576115739)) (lf 14027432137)) (node (node (lf 12013723795) (lf 131407411994831) (lf 12013723795) (lf 12013723795)) (node (lf 1400875) (lf 3539303) (lf 1400875) (lf 1400875)) (lf 140200686117047) (lf 119311307448473)) (node (node (lf 10330428900450345582600) (lf 1720444884026638398) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 16040452263) (lf 1105937) (lf 16040452263) (lf 16040452263)) (lf 125908377215173) (lf 14967038159)) (node (node (lf 2080595991) (lf 3277077) (lf 2080595991) (lf 2080595991)) (node (lf 846777897163456660) (lf 109962437656616) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416455883) (lf 130307497435301))) (node (node (node (lf 79790579942186610048679940) (lf 62129722712141) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 88859811084653856798556166) (lf 3162443) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 855787295844221082) (lf 125358687682646) (lf 855787295844221082) (lf 855787295844221082)) (lf 1531274456545771588)) (node (node (lf 99516071190675) (lf 1657386792527724592) (lf 99516071190675) (lf 99516071190675)) (node (lf 129205167022243) (lf 3473779) (lf 129205167022243) (lf 129205167022243)) (lf 106115691421881) (lf 12765570287955624935450)) (node (node (lf 1269787) (lf 17114734785) (lf 1269787) (lf 1269787)) (node (lf 132503030833321) (lf 15435874311) (lf 132503030833321) (lf 132503030833321)) (lf 98530627489893313900199942) (lf 1827025)) (node (node (lf 1297054836638056464) (lf 3277089) (lf 1297054836638056464) (lf 1297054836638056464)) (node (lf 135802102669463) (lf 117659824472116) (lf 135802102669463) (lf 135802102669463)) (lf 7315497035) (lf 135805726957799))) (node (node (node (lf 385055) (lf 139104127639781) (lf 385055) (lf 385055)) (node (lf 8486322024707295297670) (lf 3408215) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 106115557187741) (lf 16644866148) (lf 106115557187741) (lf 106115557187741)) (lf 52232641470535)) (node (node (lf 47830433718291) (lf 16712130775) (lf 47830433718291) (lf 47830433718291)) (node (lf 7315365933) (lf 3441023) (lf 7315365933) (lf 7315365933)) (lf 6644359235) (lf 68725718556701)) (node (node (lf 120407194820755) (lf 3219847) (lf 120407194820755) (lf 120407194820755)) (node (lf 12282405043) (lf 12214255633) (lf 12282405043) (lf 12282405043)) (lf 8486466157489704943750) (lf 6778806307)) (node (node (lf 6644097059) (lf 3309867) (lf 6644097059) (lf 6644097059)) (node (lf 1405154423445192728) (lf 126456051843126) (lf 1405154423445192728) (lf 1405154423445192728)) (lf 15906611405) (lf 136904835916005)))) (node (node (node (node (lf 1335429) (lf 9150666052579048063144) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 3227961) (lf 55528894341157) (lf 55528894341157)) (node (lf 136901614182553) (lf 14362869846) (lf 136901614182553) (lf 136901614182553)) (lf 16040714443)) (node (node (lf 1204243) (lf 69826572574799) (lf 1204243) (lf 1204243)) (node (lf 97318121808009) (lf 3342691) (lf 97318121808009) (lf 97318121808009)) (lf 69823216705583) (lf 136903762043093)) (node (node (lf 6715326495144419672198) (lf 2072701) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4228243495) (lf 15301910628) (lf 4228243495) (lf 4228243495)) (lf 55531042086981) (lf 1826911)) (node (node (lf 14832345243) (lf 3211535) (lf 14832345243) (lf 14832345243)) (node (lf 11363464594523139899412) (lf 119856968712216) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8560262138234951729288) (lf 1603340847750594628))) (node (node (node (lf 1351813) (lf 131407411962059) (lf 1351813) (lf 1351813)) (node (lf 8412526040113556504708) (lf 3227973) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 11584834533905444192282) (lf 138551887888456) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 5704933443)) (node (node (lf 15944596496403) (lf 140203773452463) (lf 15944596496403) (lf 15944596496403)) (node (lf 58827831861283) (lf 3457387) (lf 58827831861283) (lf 58827831861283)) (lf 105015911309471) (lf 16711884953)) (node (node (lf 119307280507029) (lf 17114587327) (lf 119307280507029) (lf 119307280507029)) (node (lf 62125695688745) (lf 12080701492) (lf 62125695688745) (lf 62125695688745)) (lf 8412670170696942895236) (lf 140202699612375)) (node (node (lf 6375596055) (lf 3375385) (lf 6375596055) (lf 6375596055)) (node (lf 34638307680295) (lf 125355600674856) (lf 34638307680295) (lf 34638307680295)) (lf 129207314784459) (lf 1062975421309026468))) (node (node (node (lf 7379382255801213173892) (lf 68726792478797) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127004935774371) (lf 3490125) (lf 127004935774371) (lf 127004935774371)) (node (lf 1548349) (lf 16644751446) (lf 1548349) (lf 1548349)) (lf 1531274456545656852)) (node (node (lf 117110136283283) (lf 16175177961) (lf 117110136283283) (lf 117110136283283)) (node (lf 1053944578930204834) (lf 3187075) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 12953559225) (lf 121510733373595)) (node (node (lf 50031738740763) (lf 16980582593) (lf 50031738740763) (lf 50031738740763)) (node (lf 8855301943827497287824) (lf 16107044871) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 127007083520195) (lf 14832836769)) (node (node (lf 10805829785) (lf 3309861) (lf 10805829785) (lf 10805829785)) (node (lf 135801968320663) (lf 128654940913716) (lf 135801968320663) (lf 135801968320663)) (lf 6241755205) (lf 135805324288167))) (node (node (node (lf 1302673) (lf 139104127639725) (lf 1302673) (lf 1302673)) (node (lf 31339370061863) (lf 3539287) (lf 31339370061863) (lf 31339370061863)) (node (lf 139100906021045) (lf 131956831289446) (lf 139100906021045) (lf 139100906021045)) (lf 1540282755446358038)) (node (node (lf 30238650327059) (lf 17114783927) (lf 30238650327059) (lf 30238650327059)) (node (lf 15906218155) (lf 1105925) (lf 15906218155) (lf 15906218155)) (lf 13624713411) (lf 14832853197)) (node (node (lf 981871590655615122) (lf 3350935) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12550856883) (lf 13422362641) (lf 12550856883) (lf 12550856883)) (lf 44535120437257) (lf 7181459523)) (node (node (lf 11476967587) (lf 3211569) (lf 11476967587) (lf 11476967587)) (node (lf 136901614297269) (lf 138550679928886) (lf 136901614297269) (lf 136901614297269)) (lf 5436465223) (lf 132506789404873)))) (node (node (node (node (lf 1597575) (lf 9150666052578913616040) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 3391803) (lf 99517145063587) (lf 99517145063587)) (node (lf 9150449853405433495704) (lf 15705047146) (lf 9150449853405433495704) (lf 9150449853405433495704)) (lf 8781650092566125297862)) (node (node (lf 5570207763) (lf 69826438324303) (lf 5570207763) (lf 5570207763)) (node (lf 128105521225897) (lf 3457381) (lf 128105521225897) (lf 128105521225897)) (lf 11732412989545260630046) (lf 14564384921)) (node (node (lf 7896026205551422750854) (lf 1711436585126035516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 11879702699) (lf 16107044869) (lf 11879702699) (lf 11879702699)) (lf 112713432342723) (lf 69825364451359)) (node (node (lf 12684861589) (lf 3326223) (lf 12684861589) (lf 12684861589)) (node (lf 103916265447589) (lf 131951596797976) (lf 103916265447589) (lf 103916265447589)) (lf 50032947060803) (lf 1603340847750348836))) (node (node (node (lf 319495) (lf 1071986469458690250) (lf 319495) (lf 319495)) (node (lf 56627600613411) (lf 3227975) (lf 56627600613411) (lf 56627600613411)) (node (lf 103916399648939) (lf 125358553464916) (lf 103916399648939) (lf 103916399648939)) (lf 5839151123)) (node (node (lf 46731190509587) (lf 9372026984762097385646) (lf 46731190509587) (lf 46731190509587)) (node (lf 102816082665643) (lf 3441009) (lf 102816082665643) (lf 102816082665643)) (lf 140200551833775) (lf 52233044189267)) (node (node (lf 88520954912905) (lf 1148553160883421374) (lf 88520954912905) (lf 88520954912905)) (node (lf 11216124826914660876304) (lf 1572999) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 43435608825923) (lf 140202699579599)) (node (node (lf 12819112095) (lf 3490073) (lf 12819112095) (lf 12819112095)) (node (lf 11437260579666835849238) (lf 16644374568) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 129207314768067) (lf 56631493189671))) (node (node (node (lf 630829) (lf 62129722662957) (lf 630829) (lf 630829)) (node (lf 100617059360931) (lf 3342673) (lf 100617059360931) (lf 100617059360931)) (node (lf 68723570860077) (lf 126458467762266) (lf 68723570860077) (lf 68723570860077)) (lf 121510330671253)) (node (node (lf 117110136348821) (lf 679987) (lf 117110136348821) (lf 117110136348821)) (node (lf 3020251173) (lf 3416479) (lf 3020251173) (lf 3020251173)) (lf 12953460897) (lf 999920078253801626)) (node (node (lf 10404369013426501156891) (lf 2040049) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3959857203) (lf 16912449543) (lf 3959857203) (lf 3959857203)) (lf 118211393151171) (lf 1777873)) (node (node (lf 12953329821) (lf 3375401) (lf 12953329821) (lf 12953329821)) (node (lf 9076626847213796245654) (lf 139650057355316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 14027432139) (lf 131407143297191))) (node (node (node (lf 1433759) (lf 139104127590573) (lf 1433759) (lf 1433759)) (node (lf 10920688686960707141640) (lf 3490139) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 106115557138589) (lf 131957099724906) (lf 106115557138589) (lf 106115557138589)) (lf 122610110881991)) (node (node (lf 84023517438318590189256710) (lf 9372063017957162926262) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12684992677) (lf 11275378728) (lf 12684992677) (lf 12684992677)) (lf 15235375299) (lf 139103053766869)) (node (node (lf 4093878299) (lf 3514795) (lf 4093878299) (lf 4093878299)) (node (lf 12550824083) (lf 16107044881) (lf 12550824083) (lf 12550824083)) (lf 1477224663142137864) (lf 15772459235)) (node (node (lf 12013854883) (lf 3424565) (lf 12013854883) (lf 12013854883)) (node (lf 101717107875993) (lf 116560715481146) (lf 101717107875993) (lf 101717107875993)) (lf 6375989323) (lf 128108608430249)))) (node (node (node (node (lf 873787397950718084) (lf 13355938164705535475786) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229436579) (lf 3178813) (lf 125906229436579) (lf 125906229436579)) (node (lf 34638710399003) (lf 17047224446) (lf 34638710399003) (lf 34638710399003)) (lf 12396576851988690042896)) (node (node (lf 10134659219) (lf 132507192090799) (lf 10134659219) (lf 10134659219)) (node (lf 8560081976655523119240) (lf 3408231) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 106115691405471) (lf 14564368585)) (node (node (lf 84626873552489231146975240) (lf 69826438225983) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 11745452199) (lf 16912449541) (lf 11745452199) (lf 11745452199)) (lf 125907840311491) (lf 14967070935)) (node (node (lf 1302559) (lf 3473683) (lf 1302559) (lf 1302559)) (node (lf 846777897163571364) (lf 98967321215016) (lf 846777897163571364) (lf 846777897163571364)) (lf 58829979607107) (lf 130307497681093))) (node (node (node (lf 1368199) (lf 1071985919098699946) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 3424585) (lf 56628003266595) (lf 56628003266595)) (node (lf 105015911276699) (lf 16644735060) (lf 105015911276699) (lf 105015911276699)) (lf 51132995625029)) (node (node (lf 46732801155093) (lf 1657386792662171728) (lf 46732801155093) (lf 46732801155093)) (node (lf 129205167038635) (lf 3539313) (lf 129205167038635) (lf 129205167038635)) (lf 9371810785588751548574) (lf 51133398278171)) (node (node (lf 7969822190145161576596) (lf 17114800369) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751783081) (lf 14228185172) (lf 106114751783081) (lf 106114751783081)) (lf 56630151028807) (lf 14967087265)) (node (node (lf 12819095703) (lf 3277083) (lf 12819095703) (lf 12819095703)) (node (lf 105015777091751) (lf 102266661453876) (lf 105015777091751) (lf 105015777091751)) (lf 1679437) (lf 1612349146650951718))) (node (node (node (lf 1679533) (lf 68726792429613) (lf 1679533) (lf 1679533)) (node (lf 6715398561535624495238) (lf 3473749) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11658617006051033448476) (lf 139652607492186) (lf 11658617006051033448476) (lf 11658617006051033448476)) (lf 118761551593620)) (node (node (lf 7822230220957683957892) (lf 1859763) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094042157) (lf 3539325) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 68725718605909)) (node (node (lf 102814874558611) (lf 1144052860462170304) (lf 102814874558611) (lf 102814874558611)) (node (lf 3691405347) (lf 10200743953) (lf 3691405347) (lf 3691405347)) (lf 7896134315035445444742) (lf 1859683)) (node (node (lf 2617548835) (lf 3522857) (lf 2617548835) (lf 2617548835)) (node (lf 31339772813353) (lf 116560447045686) (lf 31339772813353) (lf 31339772813353)) (lf 14027432133) (lf 9076843046387410583718))) (node (node (node (lf 139273) (lf 9298226494919463764140) (lf 139273) (lf 139273)) (node (lf 97318121824421) (lf 3277151) (lf 97318121824421) (lf 97318121824421)) (node (lf 9298023808194401697964) (lf 16644964464) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1108007568621101254)) (node (node (lf 118207768879251) (lf 136905775456473) (lf 118207768879251) (lf 118207768879251)) (node (lf 1433647) (lf 1572869) (lf 1433647) (lf 1433647)) (lf 46734143692867) (lf 14832804045)) (node (node (lf 6241394717) (lf 3227913) (lf 6241394717) (lf 6241394717)) (node (lf 33538661834789) (lf 17046683665) (lf 33538661834789) (lf 33538661834789)) (lf 114912455614601) (lf 15504007363)) (node (node (lf 8338730055520019054755) (lf 3359031) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115288703129) (lf 126456320278586) (lf 106115288703129) (lf 106115288703129)) (lf 7449862223) (lf 136904835899593))))) (node (node (node (node (node (lf 548883) (lf 132506789159081) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 3522871) (lf 29140078370853) (lf 29140078370853)) (node (lf 106115288604825) (lf 139650460008506) (lf 106115288604825) (lf 106115288604825)) (lf 16040730831)) (node (node (lf 1319057) (lf 69826572574823) (lf 1319057) (lf 1319057)) (node (lf 101716168335497) (lf 3195235) (lf 101716168335497) (lf 101716168335497)) (node (lf 1564735) (lf 139654889193596) (lf 1564735) (lf 1564735)) (lf 1108007568553853078)) (node (node (lf 118208171532435) (lf 16711884985) (lf 118208171532435) (lf 118208171532435)) (node (lf 3154468903) (lf 14228168788) (lf 3154468903) (lf 3154468903)) (lf 46734412161093) (lf 139103053717709)) (node (node (lf 10805813403) (lf 3293453) (lf 10805813403) (lf 10805813403)) (node (lf 11363464596172608782372) (lf 109961363914776) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 8560262142083443769540) (lf 1876069))) (node (node (node (lf 565253) (lf 131407546245323) (lf 565253) (lf 565253)) (node (lf 6641602578041397330052) (lf 3547567) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11584834534455804051498) (lf 128656283091016) (lf 11584834534455804051498) (lf 11584834534455804051498)) (lf 8855378520966094717072)) (node (node (lf 12013756563) (lf 131407411994799) (lf 12013756563) (lf 12013756563)) (node (lf 58827831877675) (lf 3359083) (lf 58827831877675) (lf 58827831877675)) (lf 140200686117039) (lf 136903762026649)) (node (node (lf 88520954929301) (lf 17114783967) (lf 88520954929301) (lf 88520954929301)) (node (lf 16040583343) (lf 10200743943) (lf 16040583343) (lf 16040583343)) (lf 125908377247941) (lf 17114587351)) (node (node (lf 4228112411) (lf 3211543) (lf 4228112411) (lf 4228112411)) (node (lf 1499191) (lf 116559507521576) (lf 1499191) (lf 1499191)) (lf 129206509478091) (lf 1062977070778040516))) (node (node (node (lf 79791760605864921497911300) (lf 62129722712109) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 88859811120685952352403462) (lf 3195211) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 855787295844155546) (lf 126458199326806) (lf 855787295844155546) (lf 855787295844155546)) (lf 1531274456545771540)) (node (node (lf 117108257235091) (lf 16175194349) (lf 117108257235091) (lf 117108257235091)) (node (lf 837765199746654370) (lf 3539315) (lf 837765199746654370) (lf 837765199746654370)) (lf 12953575613) (lf 12765561280206010400794)) (node (node (lf 32437539397651) (lf 2089153) (lf 32437539397651) (lf 32437539397651)) (node (lf 132504104607913) (lf 15436144742) (lf 132504104607913) (lf 132504104607913)) (lf 98531217785703672605851654) (lf 1826977)) (node (node (lf 106113677910173) (lf 3522851) (lf 106113677910173) (lf 106113677910173)) (node (lf 105015642742935) (lf 119858847760436) (lf 105015642742935) (lf 105015642742935)) (lf 5436448837) (lf 131407277777095))) (node (node (node (lf 647199) (lf 130307900350669) (lf 647199) (lf 647199)) (node (lf 1384489) (lf 3424599) (lf 1384489) (lf 1384489)) (node (lf 139101174472891) (lf 138553766936676) (lf 139101174472891) (lf 139101174472891)) (lf 52232641470487)) (node (node (lf 30238650343447) (lf 16712130743) (lf 30238650343447) (lf 30238650343447)) (node (lf 11879686315) (lf 3473791) (lf 11879686315) (lf 11879686315)) (lf 5570650179) (lf 12839352759550854397980)) (node (node (lf 120409073901723) (lf 3227907) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550840499) (lf 12215001142) (lf 12550840499) (lf 12550840499)) (lf 1646665) (lf 7181492323)) (node (node (lf 6644129827) (lf 3326251) (lf 6644129827) (lf 6644129827)) (node (lf 106115288719541) (lf 128655075131446) (lf 106115288719541) (lf 106115288719541)) (lf 8707854109071898132676) (lf 128108608659657)))) (node (node (node (node (lf 1597573) (lf 8855486620552901755048) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 3277113) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7084382990303170461848) (lf 14631305306) (lf 7084382990303170461848) (lf 7084382990303170461848)) (lf 14966972615)) (node (node (lf 1543675923) (lf 69826572574767) (lf 1543675923) (lf 1543675923)) (node (lf 128104984289445) (lf 3375461) (lf 128104984289445) (lf 128104984289445)) (lf 69823216705567) (lf 119311441764505)) (node (node (lf 7895918115861830975622) (lf 208915598770268) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7449468967) (lf 15436128358) (lf 7449468967) (lf 7449468967)) (lf 97926090784102505085681668) (lf 69825364451415)) (node (node (lf 10805813397) (lf 3244303) (lf 10805813397) (lf 10805813397)) (node (lf 11363464596172608667668) (lf 125354526933016) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 8560262142083443769480) (lf 1603340847750594596))) (node (node (node (lf 1613957) (lf 131407411962027) (lf 1613957) (lf 1613957)) (node (lf 8412526040113757855876) (lf 3342661) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 105016045559987) (lf 139651399532616) (lf 105016045559987) (lf 105016045559987)) (lf 5704933395)) (node (node (lf 29138736029715) (lf 9372026984762366017742) (lf 29138736029715) (lf 29138736029715)) (node (lf 10994520702001000833058) (lf 3285391) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 140200551866551) (lf 136903761928345)) (node (node (lf 101715631349911) (lf 140204310388927) (lf 101715631349911) (lf 101715631349911)) (node (lf 62125695672361) (lf 12214919222) (lf 62125695672361) (lf 62125695672361)) (lf 8412670172895966150788) (lf 122610245099679)) (node (node (lf 6375858207) (lf 3408153) (lf 6375858207) (lf 6375858207)) (node (lf 11437260579666835947558) (lf 126455112319016) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 120410416439491) (lf 1062977070777794724))) (node (node (node (lf 7379454313395251101828) (lf 68726792478765) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 100617059377319) (lf 3457359) (lf 100617059377319) (lf 100617059377319)) (node (lf 33539064504365) (lf 138552827412566) (lf 33539064504365) (lf 33539064504365)) (lf 121510599237829)) (node (node (lf 99516339658901) (lf 16175145137) (lf 99516339658901) (lf 99516339658901)) (node (lf 1053944579064422562) (lf 3219847) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12953559217) (lf 122610245001371)) (node (node (lf 50031738707987) (lf 2072817) (lf 50031738707987) (lf 50031738707987)) (node (lf 8855301943827363070096) (lf 16107233392) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 118211393167559) (lf 1810641)) (node (node (lf 12953329823) (lf 3211559) (lf 12953329823) (lf 12953329823)) (node (lf 7010591510958326464662) (lf 131953475846196) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 7315497029) (lf 128108608413863))) (node (node (node (lf 1302663) (lf 132507057823949) (lf 1302663) (lf 1302663)) (node (lf 31339370061861) (lf 3359067) (lf 31339370061861) (lf 31339370061861)) (node (lf 139100906021037) (lf 16644882534) (lf 139100906021037) (lf 139100906021037)) (lf 1540278906820018198)) (node (node (lf 47832446984211) (lf 16577781975) (lf 47832446984211) (lf 47832446984211)) (node (lf 11879686309) (lf 1089553) (lf 11879686309) (lf 11879686309)) (lf 15235326147) (lf 16980353243)) (node (node (lf 1286173) (lf 3416479) (lf 1286173) (lf 1286173)) (node (lf 12282388643) (lf 14227767313) (lf 12282388643) (lf 12282388643)) (lf 1477224663142154308) (lf 7181459491)) (node (node (lf 12013838499) (lf 3309873) (lf 12013838499) (lf 12013838499)) (node (lf 106115288719529) (lf 139650191573046) (lf 106115288719529) (lf 106115288719529)) (lf 6376005711) (lf 132506789404841)))) (node (node (node (node (lf 1335443) (lf 1925227) (lf 1335443) (lf 1335443)) (node (lf 125905424130211) (lf 3440955) (lf 125905424130211) (lf 125905424130211)) (node (lf 9150449853405299277976) (lf 16107700336) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 1712209)) (node (node (lf 1812127763) (lf 69826438324271) (lf 1812127763) (lf 1812127763)) (node (lf 128104984289417) (lf 3506533) (lf 128104984289417) (lf 128104984289417)) (lf 11732696719070832476190) (lf 136903762043081)) (node (node (lf 1253401) (lf 16980484285) (lf 1253401) (lf 1253401)) (node (lf 11879702695) (lf 16107217008) (lf 11879702695) (lf 11879702695)) (lf 117111478853827) (lf 69825364418639)) (node (node (lf 14832345237) (lf 3358995) (lf 14832345237) (lf 14832345237)) (node (lf 103916265447573) (lf 16644243480) (lf 103916265447573) (lf 103916265447573)) (lf 58829979623499) (lf 130307766132963))) (node (node (node (lf 581639) (lf 1071986469458690218) (lf 581639) (lf 581639)) (node (lf 30239724216359) (lf 3342663) (lf 30239724216359) (lf 30239724216359)) (node (lf 103916399648923) (lf 126458065109076) (lf 103916399648923) (lf 103916399648923)) (lf 6107586627)) (node (node (lf 46732801122323) (lf 1974385) (lf 46732801122323) (lf 46732801122323)) (node (lf 129204361732267) (lf 3457393) (lf 129204361732267) (lf 129204361732267)) (lf 140200551833759) (lf 52233044189259)) (node (node (lf 119307280490633) (lf 17114833145) (lf 119307280490633) (lf 119307280490633)) (node (lf 97318524526761) (lf 13422362631) (lf 97318524526761) (lf 97318524526761)) (lf 47833655337027) (lf 140202699579551)) (node (node (lf 10671579287) (lf 3522841) (lf 10671579287) (lf 10671579287)) (node (lf 11437260579116744491030) (lf 138549740404776) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 981897982156300482) (lf 1612349146651181126))) (node (node (node (lf 9887797121271134814212) (lf 68727060930637) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 127005338427555) (lf 3375445) (lf 127005338427555) (lf 127005338427555)) (node (lf 68723570860061) (lf 131956025983066) (lf 68723570860061) (lf 68723570860061)) (lf 120960776315076)) (node (node (lf 6641530511650192507012) (lf 203416228479026) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094009387) (lf 3441021) (lf 4094009387) (lf 4094009387)) (lf 7121298999747529801888) (lf 120960977551514)) (node (node (lf 87421711769747) (lf 16712081601) (lf 87421711769747) (lf 87421711769747)) (node (lf 3557187619) (lf 16912539772) (lf 3557187619) (lf 3557187619)) (lf 127007486173379) (lf 1777825)) (node (node (lf 12953329817) (lf 3408169) (lf 12953329817) (lf 12953329817)) (node (lf 9076653869361651826838) (lf 102266795671606) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 13758980293) (lf 9076870068535266394310))) (node (node (node (lf 1695903) (lf 9298240007368016167116) (lf 1695903) (lf 1695903)) (node (lf 10920724715757726105608) (lf 3178845) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 139101174472885) (lf 16644915306) (lf 139101174472885) (lf 139101174472885)) (lf 135804653084887)) (node (node (lf 84023517546408279781031942) (lf 16712130793) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 15906218149) (lf 12080685108) (lf 15906218149) (lf 15906218149)) (lf 1017924579749298371) (lf 121510733455517)) (node (node (lf 6241361947) (lf 3547567) (lf 6241361947) (lf 6241361947)) (node (lf 6863008549520194945170) (lf 2031633) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 114912455614661) (lf 15369789635)) (node (node (lf 15235080355) (lf 3473717) (lf 15235080355) (lf 15235080355)) (node (lf 136901614297257) (lf 117660227125306) (lf 136901614297257) (lf 136901614297257)) (lf 7449731147) (lf 136905372803301)))) (node (node (node (node (lf 1089541) (lf 13355938164705535475754) (lf 1089541) (lf 1089541)) (node (lf 99517413531813) (lf 3277117) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064487979) (lf 116561655005256) (lf 33539064487979) (lf 33539064487979)) (lf 114912858317001)) (node (node (lf 10403094675) (lf 140203907735759) (lf 10403094675) (lf 10403094675)) (node (lf 8560118005452542083208) (lf 3424615) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 140200686117051) (lf 16711885013)) (node (node (lf 10330428900450345598996) (lf 210015244632158) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 12819226795) (lf 16912523388) (lf 12819226795) (lf 12819226795)) (lf 125908377182403) (lf 14967070927)) (node (node (lf 2214846487) (lf 3490067) (lf 2214846487) (lf 2214846487)) (node (lf 846777897163571348) (lf 100066832859176) (lf 846777897163571348) (lf 846777897163571348)) (lf 12175256455500821782594) (lf 130307766132933))) (node (node (node (lf 1630343) (lf 1941613) (lf 1630343) (lf 1630343)) (node (lf 56628540137507) (lf 3457353) (lf 56628540137507) (lf 56628540137507)) (node (lf 105015911211163) (lf 138552693194836) (lf 105015911211163) (lf 105015911211163)) (lf 51132995624981)) (node (node (lf 46732801187861) (lf 1657386792662171696) (lf 46732801187861) (lf 46732801187861)) (node (lf 102816082649251) (lf 3359091) (lf 102816082649251) (lf 102816082649251)) (lf 9371810785588751483038) (lf 52232909905947)) (node (node (lf 7969822186296669536392) (lf 2089209) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030849705) (lf 14362001415) (lf 132503030849705) (lf 132503030849705)) (lf 56630687899719) (lf 14967054545)) (node (node (lf 14966579351) (lf 3490077) (lf 14966579351) (lf 14966579351)) (node (lf 105015777091735) (lf 12886376500) (lf 105015777091735) (lf 105015777091735)) (lf 5436448843) (lf 13208364209366475784230))) (node (node (node (lf 918828892453732484) (lf 132507057873125) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 8486285992611741450374) (lf 3490133) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11658900734477227884572) (lf 126459138850916) (lf 11658900734477227884572) (lf 11658900734477227884572)) (lf 120960574849172)) (node (node (lf 7822230220957885309060) (lf 16510632114) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7315267629) (lf 3359103) (lf 7315267629) (lf 7315267629)) (lf 6644342851) (lf 68725718605901)) (node (node (lf 120407060603027) (lf 3162371) (lf 120407060603027) (lf 120407060603027)) (node (lf 3691405331) (lf 10201735192) (lf 3691405331) (lf 3691405331)) (lf 8486430125394151096454) (lf 6913040483)) (node (node (lf 2885984291) (lf 3162411) (lf 2885984291) (lf 2885984291)) (node (lf 31339772813337) (lf 117659958689846) (lf 31339772813337) (lf 31339772813337)) (lf 15906513101) (lf 9076870068535266164902))) (node (node (node (lf 270353) (lf 9298240007367613317292) (lf 270353) (lf 270353)) (node (lf 101716168335525) (lf 3318163) (lf 101716168335525) (lf 101716168335525)) (node (lf 9298023808194401697948) (lf 138554572243056) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 999917878962077846)) (node (node (lf 100615985504407) (lf 136905775456441) (lf 100615985504407) (lf 100615985504407)) (node (lf 3288719403) (lf 1572997) (lf 3288719403) (lf 3288719403)) (lf 55530236715075) (lf 16980353237)) (node (node (lf 4093878293) (lf 3178765) (lf 4093878293) (lf 4093878293)) (node (lf 29140480991253) (lf 98966247473176) (lf 29140480991253) (lf 29140480991253)) (lf 128107668906183) (lf 15504007331)) (node (node (lf 1351717) (lf 3408183) (lf 1351717) (lf 1351717)) (node (lf 136902151184565) (lf 128655343566906) (lf 136902151184565) (lf 136902151184565)) (lf 100949364644900102929465414) (lf 136904835899561))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136904835670185) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528357437477) (lf 3178809) (lf 55528357437477) (lf 55528357437477)) (node (lf 136902151184553) (lf 13423345736) (lf 136902151184553) (lf 136902151184553)) (lf 13893198023)) (node (node (lf 1450129) (lf 62129856897103) (lf 1450129) (lf 1450129)) (node (lf 128105521160359) (lf 3228003) (lf 128105521160359) (lf 128105521160359)) (lf 34638576148527) (lf 14564384981)) (node (node (lf 118209782145171) (lf 136904835801273) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228243499) (lf 14362001413) (lf 4228243499) (lf 4228243499)) (lf 55530505183301) (lf 139103053717661)) (node (node (lf 10537361557) (lf 3326221) (lf 10537361557) (lf 10537361557)) (node (lf 11363464596172608782356) (lf 116558433779736) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7969930299079227113608) (lf 59930162520101))) (node (node (node (lf 1122437) (lf 131407546245291) (lf 1122437) (lf 1122437)) (node (lf 8412490009117514285188) (lf 3178821) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11584834534455804051482) (lf 131954818023496) (lf 11584834534455804051482) (lf 11584834534455804051482)) (lf 5839167571)) (node (node (lf 801725406134829203) (lf 140203773485263) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 32438747488291) (lf 3391851) (lf 32438747488291) (lf 32438747488291)) (lf 140200686117023) (lf 16711885001)) (node (node (lf 84122774184073) (lf 17114783935) (lf 84122774184073) (lf 84122774184073)) (node (lf 8781505959783715651750) (lf 10201653272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7822338331541218279556) (lf 14967038111)) (node (node (lf 6375596059) (lf 3227927) (lf 6375596059) (lf 6375596059)) (node (lf 34638441930791) (lf 117659019165736) (lf 34638441930791) (lf 34638441930791)) (lf 120410282221763) (lf 1062977070778040484))) (node (node (node (lf 110512261243017) (lf 68726792478821) (lf 110512261243017) (lf 110512261243017)) (node (lf 96218610196643) (lf 3244363) (lf 96218610196643) (lf 96218610196643)) (node (lf 846779546229620890) (lf 128657222615126) (lf 846779546229620890) (lf 846779546229620890)) (lf 1531270608053633044)) (node (node (lf 99516339626131) (lf 16175194345) (lf 99516339626131) (lf 99516339626131)) (node (lf 1053937981860438178) (lf 3252619) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12953575609) (lf 12765570287405265141786)) (node (node (lf 50031738724379) (lf 16980582641) (lf 50031738724379) (lf 50031738724379)) (node (lf 8855234388183685070992) (lf 15704342535) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 113812943986883) (lf 14832836817)) (node (node (lf 10805829789) (lf 3195173) (lf 10805829789) (lf 10805829789)) (node (lf 135802505322663) (lf 125356405981236) (lf 135802505322663) (lf 135802505322663)) (lf 6241787981) (lf 131407277777063))) (node (node (node (lf 647215) (lf 130307900350637) (lf 647215) (lf 647215)) (node (lf 26940786663461) (lf 3473751) (lf 26940786663461) (lf 26940786663461)) (node (lf 103916399665325) (lf 139653278580836) (lf 103916399665325) (lf 103916399665325)) (lf 52232641372183)) (node (node (lf 47830836387863) (lf 17114783975) (lf 47830836387863) (lf 47830836387863)) (node (lf 11611234469) (lf 3506559) (lf 11611234469) (lf 11611234469)) (lf 6644392003) (lf 12839492372788972978204)) (node (node (lf 120409073868947) (lf 3293443) (lf 120409073868947) (lf 120409073868947)) (node (lf 12148170915) (lf 1572881) (lf 12148170915) (lf 12148170915)) (lf 44535120453701) (lf 6913024067)) (node (node (lf 87650737709102135901454371) (lf 3522863) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 101717107974313) (lf 131953610063926) (lf 101717107974313) (lf 101717107974313)) (lf 1695823) (lf 128108608659625)))) (node (node (node (node (lf 1204359) (lf 9150634525732254580904) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 3309881) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 9150449853405433594024) (lf 15302393956) (lf 9150449853405433594024) (lf 9150449853405433594024)) (lf 16040714439)) (node (node (lf 1812111379) (lf 69826438324327) (lf 1812111379) (lf 1812111379)) (node (lf 128105521160357) (lf 3391845) (lf 128105521160357) (lf 128105521160357)) (lf 69823216672815) (lf 14564384969)) (node (node (lf 7896026202252887867526) (lf 208915598770236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 7449600047) (lf 15704342533) (lf 7449600047) (lf 7449600047)) (lf 97926681079912863791333380) (lf 52232909938719)) (node (node (lf 12684894365) (lf 3260687) (lf 12684894365) (lf 12684894365)) (node (lf 101716973740181) (lf 126454038577176) (lf 101716973740181) (lf 101716973740181)) (lf 8560262142083443753096) (lf 1603336999258325028))) (node (node (node (lf 73735) (lf 131407411765419) (lf 73735) (lf 73735)) (node (lf 1368103) (lf 3162439) (lf 1368103) (lf 1368103)) (node (lf 105016045559979) (lf 117661971955796) (lf 105016045559979) (lf 105016045559979)) (lf 6107619411)) (node (node (lf 46730922074131) (lf 9372026984762366017710) (lf 46730922074131) (lf 46730922074131)) (node (lf 10994736874783114616866) (lf 3375473) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 140200551866543) (lf 9150562459341049888920)) (node (node (lf 101715094462601) (lf 140204310257855) (lf 101715094462601) (lf 101715094462601)) (node (lf 11215841098488869093392) (lf 12483354682) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 8412670172896167501956) (lf 140202699612367)) (node (node (lf 10805829787) (lf 3424537) (lf 10805829787) (lf 10805829787)) (node (lf 11437260579666835947542) (lf 128654135607336) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 129206509461699) (lf 1892455))) (node (node (node (lf 368669) (lf 68727060930661) (lf 368669) (lf 368669)) (node (lf 127005338443943) (lf 3178833) (lf 127005338443943) (lf 127005338443943)) (node (lf 33539064504349) (lf 139652339056726) (lf 33539064504349) (lf 33539064504349)) (lf 121510599237781)) (node (node (lf 117108525703317) (lf 811091) (lf 117108525703317) (lf 117108525703317)) (node (lf 1417261) (lf 3375485) (lf 1417261) (lf 1417261)) (lf 12953559201) (lf 122060556427466)) (node (node (lf 10404224882845128286226) (lf 16980517057) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466419) (lf 2031623) (lf 1466419) (lf 1466419)) (lf 127007486189767) (lf 14832771233)) (node (node (lf 106113677893785) (lf 3227943) (lf 106113677893785) (lf 106113677893785)) (node (lf 9076653869361651925158) (lf 16644472884) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 7315628109) (lf 131407143526599))) (node (node (node (lf 1433735) (lf 132507057823917) (lf 1433735) (lf 1433735)) (node (lf 26940786647049) (lf 3391835) (lf 26940786647049) (lf 26940786647049)) (node (lf 139100906021021) (lf 138553901154406) (lf 139100906021021) (lf 139100906021021)) (lf 1540282755446259734)) (node (node (lf 47832447049751) (lf 16577781943) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685025453) (lf 10200743941) (lf 12685025453) (lf 12685025453)) (lf 13624729795) (lf 14832853149)) (node (node (lf 2214830107) (lf 3449251) (lf 2214830107) (lf 2214830107)) (node (lf 12282388627) (lf 14362001425) (lf 12282388627) (lf 12282388627)) (lf 1477220814650114056) (lf 106993846205060452603936802)) (node (node (lf 15235063971) (lf 3375413) (lf 15235063971) (lf 15235063971)) (node (lf 106115288719513) (lf 12886425658) (lf 106115288719513) (lf 106115288719513)) (lf 7449747535) (lf 136904835915977)))) (node (node (node (node (lf 1597587) (lf 59930565173291) (lf 1597587) (lf 1597587)) (node (lf 99517413499043) (lf 3506491) (lf 99517413499043) (lf 99517413499043)) (node (lf 1531963) (lf 2031808) (lf 1531963) (lf 1531963)) (lf 62127843434569)) (node (node (lf 5570256915) (lf 69826438291535) (lf 5570256915) (lf 5570256915)) (node (lf 6789194545579406164104) (lf 3539301) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691405495) (lf 119311441666201)) (node (node (lf 13745439023113) (lf 139104060407996) (lf 13745439023113) (lf 13745439023113)) (node (lf 12819243183) (lf 2031621) (lf 12819243183) (lf 12819243183)) (lf 125907571876035) (lf 69825364418591)) (node (node (lf 14832607389) (lf 3391763) (lf 14832607389) (lf 14832607389)) (node (lf 101716973625493) (lf 138548666662936) (lf 101716973625493) (lf 101716973625493)) (lf 50033081278531) (lf 128108474425541))) (node (node (node (lf 1122439) (lf 1071986469458493610) (lf 1122439) (lf 1122439)) (node (lf 56628003282983) (lf 3375433) (lf 56628003282983) (lf 56628003282983)) (node (lf 103916399583387) (lf 128657088397396) (lf 103916399583387) (lf 103916399583387)) (lf 6107586579)) (node (node (lf 29139004497941) (lf 62129856946225) (lf 29139004497941) (lf 29139004497941)) (node (lf 102815948431523) (lf 3482023) (lf 102815948431523) (lf 102815948431523)) (lf 7084410014100092207262) (lf 52233044189211)) (node (node (lf 6789122479188201341064) (lf 17114833137) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106114751783085) (lf 13422878792) (lf 106114751783085) (lf 106114751783085)) (lf 56629748359235) (lf 14967087313)) (node (node (lf 12819095707) (lf 3162395) (lf 12819095707) (lf 12819095707)) (node (lf 101717107957927) (lf 139649252048936) (lf 101717107957927) (lf 101717107957927)) (lf 1053955576194228418) (lf 1612349146651181094))) (node (node (node (lf 1417373) (lf 68727060930605) (lf 1417373) (lf 1417373)) (node (lf 127005875298467) (lf 3391829) (lf 127005875298467) (lf 127005875298467)) (node (lf 68723570810925) (lf 16644784218) (lf 68723570810925) (lf 68723570810925)) (lf 990910679573102740)) (node (node (lf 7822122132367603810436) (lf 2023651) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7315234859) (lf 3473789) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 122060489179290)) (node (node (lf 102815008792731) (lf 2040001) (lf 102815008792731) (lf 102815008792731)) (node (lf 3557187603) (lf 17046683655) (lf 3557187603) (lf 3557187603)) (lf 127008023044291) (lf 1712289)) (node (node (lf 7084274890716363292816) (lf 3424553) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 9076653868811560468630) (lf 12886392886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 14832738507) (lf 9076870068535266394278))) (node (node (node (lf 1695919) (lf 9298240007368016167084) (lf 1695919) (lf 1695919)) (node (lf 10920724719606218145800) (lf 3277149) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 139101174472877) (lf 138554169589866) (lf 139101174472877) (lf 139101174472877)) (lf 119311441649815)) (node (node (lf 87421443301523) (lf 16712130777) (lf 87421443301523) (lf 87421443301523)) (node (lf 15906349229) (lf 12214902838) (lf 15906349229) (lf 15906349229)) (lf 1613893) (lf 139103053766861)) (node (node (lf 2214830101) (lf 3383707) (lf 2214830101) (lf 2214830101)) (node (lf 1482805) (lf 2031761) (lf 1482805) (lf 1482805)) (lf 128106595147973) (lf 15369789603)) (node (node (lf 12013887651) (lf 3506485) (lf 12013887651) (lf 12013887651)) (node (lf 136901614297241) (lf 119859250413626) (lf 136901614297241) (lf 136901614297241)) (lf 6375989319) (lf 132506789388489)))) (node (node (node (node (lf 73733) (lf 13355938164705535279146) (lf 73733) (lf 73733)) (node (lf 125905692598437) (lf 3277119) (lf 125905692598437) (lf 125905692598437)) (node (lf 33539064487963) (lf 117661166649416) (lf 33539064487963) (lf 33539064487963)) (lf 14027448525)) (node (node (lf 12013707411) (lf 140203907735727) (lf 12013707411) (lf 12013707411)) (node (lf 8560118009301034123400) (lf 3457383) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 106115691372719) (lf 14564368537)) (node (node (lf 10330428896601853558792) (lf 210015244632126) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16040452267) (lf 17046741118) (lf 16040452267) (lf 16040452267)) (lf 117111747322053) (lf 17114587355)) (node (node (lf 4228128799) (lf 3522835) (lf 4228128799) (lf 4228128799)) (node (lf 828761849185206420) (lf 102265856147496) (lf 828761849185206420) (lf 828761849185206420)) (lf 12175328513094859710530) (lf 130307766132901))) (node (node (node (lf 1122313) (lf 62129722712165) (lf 1122313) (lf 1122313)) (node (lf 56628540203047) (lf 3490121) (lf 56628540203047) (lf 56628540203047)) (node (lf 102816351084699) (lf 139652204838996) (lf 102816351084699) (lf 102816351084699)) (lf 46734814781461)) (node (node (lf 83418980732527781374738436) (lf 13577312605488510795824) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 129204361715875) (lf 3391859) (lf 129204361715875) (lf 129204361715875)) (lf 9371810785588483047582) (lf 12765570287955625001034)) (node (node (lf 7969822190145161576584) (lf 17114800321) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607919) (lf 14362402902) (lf 132504104607919) (lf 132504104607919)) (lf 56630687883331) (lf 1827033)) (node (node (lf 14966841503) (lf 3178785) (lf 14966841503) (lf 14966841503)) (node (lf 135802505339063) (lf 109963242962996) (lf 135802505339063) (lf 135802505339063)) (lf 5167996997) (lf 128108608643271))) (node (node (node (lf 385031) (lf 132507057873101) (lf 385031) (lf 385031)) (node (lf 8486322021408760414342) (lf 3539285) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 106115557187765) (lf 128658162139236) (lf 106115557187765) (lf 106115557187765)) (lf 990910679573102740)) (node (node (lf 1237015) (lf 17114800375) (lf 1237015) (lf 1237015)) (node (lf 4094009381) (lf 3383707) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 68725718605853)) (node (node (lf 120409073885339) (lf 3187075) (lf 120409073885339) (lf 120409073885339)) (node (lf 3959840803) (lf 12080021521) (lf 3959840803) (lf 3959840803)) (lf 8486466154191170060422) (lf 7181475939)) (node (node (lf 6644080675) (lf 3195179) (lf 6644080675) (lf 6644080675)) (node (lf 31339772715033) (lf 119858981978166) (lf 31339772715033) (lf 31339772715033)) (lf 14832738501) (lf 9076870067985174806694))) (node (node (node (lf 401425) (lf 1957999) (lf 401425) (lf 401425)) (node (lf 128104447402149) (lf 3342687) (lf 128104447402149) (lf 128104447402149)) (node (lf 9298023808194401632412) (lf 139654083887216) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1108007568621101206)) (node (node (lf 118208171548823) (lf 136905775325369) (lf 118208171548823) (lf 118208171548823)) (node (lf 3288719399) (lf 13422362629) (lf 3288719399) (lf 3288719399)) (lf 46734412128323) (lf 14832803997)) (node (node (lf 6241361941) (lf 3195149) (lf 6241361941) (lf 6241361941)) (node (lf 33538930286629) (lf 100065759117336) (lf 33538930286629) (lf 33538930286629)) (lf 128107132035269) (lf 15772442819)) (node (node (lf 29139809902627) (lf 3424567) (lf 29139809902627) (lf 29139809902627)) (node (lf 101716973658265) (lf 131953878499386) (lf 101716973658265) (lf 101716973658265)) (lf 14027448523) (lf 128108474212521))))))
set_option maxRecDepth 524288 in
private def p2474790 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e943e284f49cb320f43d34e5788a2244272ac44b1221394e71187ba9ca333f45674e4f91762b7656e8e4d95be2aba725c8b3106539261b284429c8f03440a04e459b522442721cda9123939061fb813e9c7f22043b287b49c7b0dac2204e3b81960e8271cc1011b8138de70b88dc9c6b082467c4a9d905a11224b7ca9d12de2b8c48e426784ce22f2719c7e3116538c667e8a549a1334240344e2f8aa21fbc34a858c9c5b1a544844e2b81760e22714c2390f6d34de11c88d50f6e34dc55f4e27875a389657189ff959227fa711cae31c432b2454e4d1d84120e1468e8cfa9c3f2b9c4b986429c3b040470dc3ef027d38663bc883294d302a43244a0394d22a045014e17802a005c3c14a6181d219aa4bbca5501d225dc530866a9c27384c1c34e158c4e190a709cd9f13dd3846441891c9c1f189c3224e0d84ae1f6a705cadd12ee3826546878c9c0f1d7c3c64e058b6e1b3a701c5b70dad380629e8dff911e1ed2489cd7b1225323e6478a909bfb0fac1b1839a9bf714f43dc4df9911e1eda6fbc63112b937d6423890e93f708e43dc49ab93f62b7c4d54df381520e7a6f8c75f1bdf20fc3c54961959a25824c5c98b00d12796074866c92d727942ce896b149137b607483b09bd70d441d74de9816e0e1a6a3c0bb1a8d379e47886849bcb08bc3db497d92fa01526f1c6271bc302ec3224ddf8a121e2a4afca930f1525764af895c9bbb14f43344ddb81760e1a155c2a505561b0435f8147029a166c2ca8cac994f329c2ce4a439596290a23ec4eb0baa14b223dc47d00ae11ea6ecc911159e25dc56e8c9e9baf028c0854dd584a20a7a23bc47908ed374e2ee85db0f4937461f683ce9b9f177c2934dcd8d4e1a4460f4dcb8bbe14b26e4c7710f511be61f0804102451bde37c86f69b8f10146e2c1d5027d370e23a839c9b4b153c3ea49f19b4a27c26e0c68d0d0136fe06786ff0cbd36f628b87a89b770d041504db9848e0a726dbc693027d36d612483d29b6723143ea4a3d956e28f2341c7230a9a1a0a6d8c83d0f4936be3a2813e9b5b148c32f4aa195421ed26d5c90d1b53346c5674da78d3224226d2cad313a9368e68686689b432b245324d9f95be29826ceccfd1519366e0348493143f263c5568a1e9b331d946cbc53d0f6936563b988dc8bdf17b42f74d9386ca32fa6c8c33b09a9363e1b2845f0735363653f899380d225ac4c94d8b88a2109a6c4c8db1069361e274855c9b0b225c48e4d8387d624224edc167089121b6436805c92eb25d44ed49d79592275a6c0cd1b151935fe5498cfa9a2f00940118d169afb148c3d24d0f991e27ca550cd0f154135ee6478a589af322146bbc75d0f6935d63ae88850f6d353e24b8d4e9ae709443eb4d718aa21f526b7cd69135935b665e8b169ad70c8403c4cbd92ae2bea50dccbd15b917be2f7891c88bb286c22e4d6995a627c26b3c71b0cfd2a3e5698a8e93672a044d94d6591c633c26b1c885123d358637d8d5f8a3e19524dbcacb136d35764038d1e9ab724842fd891e9ab31b6436849b9959a26e26abc6690bf224726aac88b1239354e4bb8add1241354638e85b10da5353e1b583d09a9b00940108d469a9708843ff87a69a93149402e4d478c4e191a4ecc8e506c60fac1e8497192e227626a2c7291a8716c436b4d418a321952439c87300b91c9647487249a7f27bc4bb8add123934f65698ad09a771a2c4844d39898a0e6a4e9c9fb12ee274a69bc96d153534d6385867e9a670d8c1f283d08e4b1a1c392867e93a7274c13a4d318e5a1a12697c87f0fad34b637486d093f325d44fc4d2b92ee2b7448f447788ee01724b9c97314b92a4e3238a93156e296a694ca5d1a4f2a044fb4d259472295e5698a569a47238c34889089a43346c51b4d1f8802242268eccc913e9346e56f8adc9a3314ec3da4d178eba1e3a4e7cac7139d34562128a1192ee2842689c02300420e22688c5511a05343e2b78a3f92e628fa686ca6515922b8a685c5510fb534264c68a33958e28ca683c5230f55341629887b49a071a243404d0186c623941f583d299ff0d4c228838499fb2b7c54c4cfb8a121e3a67cc75d0f1933de2928651074211cc67ac47100b933ce31488d499e31a2c33f4cef85fa0ab2676c7a90f4e17842934cdf8c1e337a675c2c3107533a63af883f1039339e12587f10fb5339647088dc99c71d7c423881a99c32b3c552cadf1549337e192807899bb176436a4cdb886a1b4266cc2b30889335e27b864299ab1ddc46e4cd381de03b464b4cd194022a7e55b8a9e999f02a43224ccd888606fc3684ccb82ce1b42664c9711525331e07483ae998b14243214cc384720eb2660c8e7197f1de446e496392c602d44b08006997b25dc52a4cbb8f561e943fe82249957001c1058caa8def1bdc02e4cb988de21aa65bc83510760bdc2ec805c996b0c840fd498b931632ce02a897f92c625fa658c8810f6d25764ae8006995f1dfc2d98838995b001c655c05512ba2b2c4be4ca995be27ea653ca431596293a435c86b10d20172652c72f0d9d328e1b2845f0885328646d88d91911327e244891e993b154433d4c9b8a8e32662d684f4992f08f411f8c95800e01a44b08acd1315324e4c5806899232434647c96f15a9323627684eb1065322e0808680991309443ed4c8781a2196a035c029013a061c0b4806b00b9) (q (ReplayFast.packedGroup 6 0x2b344e349a1959a26824cfcacb133d277656589dc93cf2b244f3499995922662536cad3157d02665698098949b2b4c5374a1395a6284a4e2cadf1389263e56f898e944b2b7c5364311944a0c420f3ca2503cd265651289949433289450c49b5944a26d22e8ca810ba1060e540818293232a044c84a4b950229ca2fecab70bf9235656288d493cf2b0446a49c5957a23524decac311a91dbe542876e933f2a0c3b7499d95161dba4cdca870edd265e544876e8bfb29342fe45d194961742188c9e70621079e4e281e6830726f40c14099932e02624ccc999013126564cf80989323267404c498f932a02624c3c99b013101a64c880689307263c0344055930e01524c0c98100a925a64c18054800f25a4003496792ce001a4b2c965000d33ae3c08cea99ef00b467b4495910a12526cec75d1b39396e3bd8e5a992f00cc64b4e37814a38da744c0131d113b164408d9889770db425d4eb988163b9a745c8ef1e6138b64778ec49baf0fbc75c4ce791de3a2a079c03101e50cc603f8330866701fc19941c380fa070a05fc021017d0cbe03f832e841b008c106420f8046083a07ac03101e903c601880f0848700cc121424180660902122c0330489150e01a85428a8b00d42a2450f804a143a286c0250a19186e040861a80871df4673401f803e010a022c01f0089373e3fd8e2c8973238c25c4dcb87fa363a043c0871e65361e1fc8ed29a2300f46c34cef805a373a312c02d1b95158e01c8dd68ac323b4688455f807a158a2adc03d0ab5157601e855e8a5700f42b0434d807a157206ac02d0a55013601b804c8113022431240298052035206cc02901b1035e01480d681b700a406d4347810e0d1a1a5c0870695075e043834c810b02140eb4049806e0122025c0370095337e1688cee8a4f00f466f410b8072042a086c0390219044601c8110821f00e408742618076098212dc03b04b5044e01c8112869300b429340dd80520372116c087069100ae015822c84bf00ec12f42638076098a12ec03b04b914b6016852c8a5300b4294452f805a14ba115c02b0455089e0158226845300ac114422580560892775c0291dd53aae2ea8eaa88fb00b423e4f358ffa2422799c2e506913cc61b58ec49e5f016c2414f2d808e04fa795c95718753ca62d888389e4f18742c34f258ab21f7a791c56711753c861d68e25123d3c7e2d886ce9e3b16c43bc88a310652aae55b8aaa9e37154434785849e331c2c3ac4f17891e247a78ac047028135c64768d709e2720a436a49f3959227ca788c62f1b453c3e47688dc9e1b087c3d34aa795a62a9a785c51709e93c260dc844290bf217c430805c9e0f0aec2204989931201a2782c2eb058d14462b8857309b21442781c45912213c06187830d075902de05b8459070d3bfe0bf8386930b015453e89849dfb1c3431786689df706543ac4ef99082243a77bcd3d14c53bd61b288dc9d933b2445d4ef39c223bc66d48e6092c32584003497f865e01544bf89ea9b1336242204a2b958e28aa777c30105fe0eb2776c44b088128a65668a2894cb2b24532866a9dd702740c380da9dd307cc0f8844095bb2b7445e4ee7808e1ab409f4ee59a1a2982771cda9121d2b465698ad1121d3b8617384409dbf08f43b487b6943f188c3ac4495910e22240348a1f09293b76447891c9db716ac3674ed98586110276bc5490d013b5640389089c5b238c7164ed38442363a768c5490cf53b3e4718ece9d9b1b647304e4d9d9a1ed254cce4d15313b3e4038e2c986318bc6184ecd919e19b2765c8bd1d93243c43bcd3d156121be2248441031232da436c86f10d921d643a805b10ed28be5658a2e9d8f1e343c987610a193b1612883ce9d870d64244842699e3327c5eb44bb84ae0f5a25cc1bb037e33c21eac4bb00e612e21e6c3d511b20f326b9c8ef1ae53b06248871712413a467278c9e9c1b1df44778e0c8e0f2344748891e8e071c1c382805c8e031c04381805c9d7f17ac3344ebd908222ea75dc39f0736064c06b4eb9894203f41e84ced99da00b43d44abf957e235275bc2150f4d334611c8cd10f6935ae01d8d6a9d6b0d4c1a88bd49d671a2c32c4cf38a1233cc3c58cc915853ac65a880789d5f06ec3424ead8eba1d7c634498995962622755c4eb0b6d36763da8d9d0f153aa603480f1131e2ab44d44ea786a60e12752ce770cd1334666883ac9d470d446634ea1908e2432648c78b152332445484e9f909e3a7a52ccac914b13a7e2848e9d8c86324452c496d917625b455846678cce15c274dcac9152126be56489ae9d233a445724e9990621b5a6bcc84f1af239444864e9795aa28ee5648a3a9cff1a2473f4e958eca223c7144e9381960e72502ca2514093a4654f87b49c07005c0508e029d1f20c42244e8d814a05a2745c7711ce53a2647680170aae042c3424e878eba213c6ef4e8586d62372741c5090c953a0620284d49cff23b464e4e7d84120e2273dc53d1cf319a43da8e77953e299a73ac24b0fad39ce1b188dc9ce31f8c3eb4b6996ee255c5b44e6f95ca230455acab7156939b647a88dc91d323a433d4e6b86d22372693c77104421f9c3d44a5d94ba349c1c34e69907e381a733c8850a7a39966d1891c99a70ebc66983ac931b26340344e639c4a0eba730c8411219397e00b81671c053976670881c92db25b4568890c9cb7) (ReplayFast.packedGroup 6 0x29da13cc2051eee0b744f88278a00f004425d500580222a1a68ac3531a293fee3468ffaa007323c4875001811a18cc3354819930620644d18003017d3ffe4478c6c9ffb08141c54ffb91e204041e88dc1079a0db41b7865509d200ea035cc3b16ee2c646318ff30ee601ac06780c50caa20d45438525057201727fccbdb181230cc6178c1d07e2373a40bc817055d3fde29187ac9feb23c47c048199306324c4d18fa1017e024c04789e7103210a27f9c65918753fc629186549fdf3a9c7bb8fed83fe32b27f5c51d0ca93fa61a98f77070e25a404789bb02a13f9e1a98ad5159e27cc4f38a11084e10940f28819055e013c10281511fcb02d41c54fdf86a611447f18d5b15c62b844f98d3d14263e947bb8e57084e1b847ef89b712f93f8e1a98451130626244dd8fe31cae243c37086e312fa34567bb82d71a2a27ba7f1c35315aa2b3c4f98a111fbe109a7f0c0bd07153f7e1a98fa5070e3f7605a81509fb702f47ecc38b0c8a07fc7e54fd78c5a02d43224fd5953e26f26abc7151aad3f4e38a8da31b0913fe4c484ff19253f4647087de89ff25f427f89609f9f15443424fcd8ec61d844b04fcb8c5618b44b04fc989ee1ea27b5c2391ed6247a7e3c1f105893aa62468ea89f8b27f457083af124234d606f8d349f87189c6274e09938a38227e0c36d06de2a127dfc8f11f76095c34287291f453ef634b85510d013eee12b85591f450c361d78be886070c0c186827089ff18ac27f8642934f0ebc78089a701e53dfe4788f7e9f7314243c94fb7910a30427dacc0f1f0e1fd44428c149f6731844418c5e9f63304c4418c149f5f08bc5ef4fad8c561dac4f34fab8f020ae441a4fa98c4e19aa7d3c62713cd3e961a9844f017a0e1a7d1c013001e00ea410c81d0b8620827d0c9b913be0abc2148f9f811e05427cec77310ce1eaa2b9c0410ae53e6e3b887e10f4d3e6610487929f2f18247554f959f1e109a7c9c7670ed232527c8c883193d3e3e50c8ae89eef0d4c7bb4f8d8712233c31f878e9f17221464f49b1947a26c27c4c62b0c5a25727c3cc0f0fc630427c2c10102753e0e31b8964991723c46454f818d1a3dfe080867e9efb18d45364f7b8f521e9417a82249ef304041e84f77889a08141c24f7584f209dc0ed82449ee718dc31a814b19293dc612d801903d233b27b7c6271ccd3db6686891c9ed738947a24e7b8eca39ea7b4c489075d3d9e3b2888f14da2b8448e4f658c1e156a7b1c7710fc623843ea4f618a3a13d27afc7710f493d76246848b13153d6e0a68cac9eb325844d280f09a1300d4245891d0bf234242a24f578a1e001c5164a2789c617ac3228643016a159c2e28a269eab0d4c53642ab944a2a94155881c9e973d2c0a74a278a1e289c517895d0ed21512754c48b1d51269e4d3898c9ea72cdc7a8ca6d15c13d3e28586429e9b25945234f498ec23d227a5c9b919253d263b18c949e8f18bc3354f4586b20eb27a1c2b5106d3d06301860d0b193cfe161886e9e7b034c239839c9e772f944238be090db21b402e85250f553ce618f832303f53cde12a87de9e6701dc3048f3190762b041624ee7807a00e43404ed3837a04426fcc60d0abd2f7e3b28df897172d545f74b5989122f5a5aacb3717ad2d265a48c79108e319a5a8c88110352d360dc8168969331e459d8c66968b3ab45a0c8470f152cfe5418a2316771d7c3c54b1f963e31cc4238c60966f12244904b338f022cbe1b388dc965b231c465883296571dfc46e4b298a2a161a593c77b0fa92c8e1b388dd03de0e6a041c08300992c7e420884f18bd2c760b486d4962b2c645bb805c80d71dcc28e85b30cba20cc56086d510ca01aa588cbb318022f3c5808c6295d72f845758bb8961b2e2c0748bde805b00b428e8af89617196c0ca86549613041c1e84b0589d614645794adf802a0da456f4b0188a2213c5758afd9a1e243a57cc375007200ec1e64af780b205a257ac03d00761f7a579c833158221f2578cbe9150e07c41e74aed8f562afe0f58abe95d7082467f4adf81962b4e1cf839d05e6089a566c5b30b561b24294865495971a84564c7ef12112b1e2d984f4958b1a84561c7fb12112b0641982eb10752afe173822480372c5400d4abd96122b1255bcb0515852ab657e8ac095172bdc55f4a89963a2af2543cb19156d2a1658f8aac95072c445454a8196022a2253ecaf5150d29ce5788a8494df2c345414a2396162a0225dcaf314f9021e57c8a7280f723bc25d404391c2010a01bcaed14dd009e0138036803b007451140798626021a026c0270099012601380488097009c025401f80f6007a022c07b0089007e017801e808b00bc0224013802601e2008c01100f1003e007807880372d3400d4ac5967e006a561cb3b00352b06599801a957f2cb400d4abd96aa006a55bcb5100352ab65ac801a95172d2400d4a89966e006a543cb2b00352a16593801a95072d1400d4a819682006a53ecb29003529ce597801a94df2c8c00d406f80de006a036c06d003500f601e801a807700ec00d4037806e006a511caeb003501c6038801a807300e400d405594460152003ca23000d01a653e806892cf29f44b34983955a260a4b4caad12d1266e563899a92cb2b1c4b24a0b958e282a4e4cac71391269e56389a692f72b1c4bd476f959a1dba522cacd1489277e56689de938f))) (q (ReplayFast.packedGroup 6 0x3ddc50b907912422b8c5708da11a7a284c72b842716ea30ec37186e10c7a1b6c4be866b136e068a83ccb4f20f218bc5ba90ed15c234f472b90ef8db630ea876c91d111633fc0ff8f7706a611441c38d131ed230ec7d280b50db63d744b08e570b26439e5678a250d7d41e62458f7706a6344c228907915c234f45098e57121e2dd461d86e30dc221048055079969e2dd448e888b1c22122c2468cff03fe3ddc1a98451070e344c7b490e714c630ec7d290791f42395c874ca1915b5439e1a98451070e34f45098e571dfe3e8280bc45106a6105c4f789f91422346c56d8921123a384472b890f214221fc4458c75107a215458b8b4f16ea2c443b98f5d02ea405a50bc45106a60e1c05490df142e24845708d3d21cd285e1a98451070e02a467f81ff1eee344c31c8417142e2b845728d3d1cae243c5a78b751622315c36c8eff0dba197c4be89690a4627744d18c29201a14cc05f4a17891633fc0ff8f7706a611441c38639160224747088885111643a462b862f142e2dd45a78f68942f26844ef82af21d610a450a8a1713ce292c3b784e70d8d43ae0a68147017d43a648e888b0916123467f81ff1eee0d4c22883871a2602dc0568c570c5e43a45678a25169e2dd44c68f5d12ca1b7480850e986a611441c380a921cf423472b4f8587de3e12872c57721c713a429450e199263da473750df8dd219624d8c0bb07c23e9482481c30c32141437c89b10ae536366c68718a14f429c86ed0d91fdb252460c4de98082189c05d83e106a629644d789f313ce191c08f83891bd23ddc28284dd01c63fb286dc4ef0c0e156a852ce211b42429286cc957214d39a61048e68a1af34a432350d5923a38444428c68a1a71c9c3918fa2a1a337c4867cd811c21433620c891ea19733244de505d81024172864c48b10e7223448f487190e221ca863c3e107b62e5470e8be8a18b28fc4fb50c3823e27040ce81c2a18314142b64e1d83aa1a4c70e50bf8eca29b27f0c61b00aa294a227c353089e3f8285ec50b10a23e6285dcae11c21407e3b8901ea1733dfc5eb50b78d263dfa85ac69f0dd21b3c3ac85b10ccf16ac04445cd9bd201047bb87170e2a173448f888d1306324c4e190490386186433381208b9b246c7ae8619117617342b950b39efe302a858cc111cfe302a857c8c108960ca426a50ad8d3642ae3748ff0993b1a3c64e50a992a2305a853cc1712a23202852c53d0f6a233c3344e6f911a0cac73750a388aa2442813c36d204d4286229909f90ae243a133cd75109e099c67c509d89ee3852198c989131a27a44e78f7506620b74229890e9cdf39bc48f509b81e219aa84cc2391e89425e3b482330f6d425632a909389d642462ea8528a11f14d4334508d8db21962845c6290c8541ae29a906aa113148c843c6890ca942163468658a1070c0413b50818de6196240bc1e5102d40261a986d90d6e3acc21380a9201141fe05e85051eb941f637086e320c23d7283dc61b117d3f961048fe51f9941e61a984511bb6122437086e31eba113405a8ea91f5141de3568ac2a01726144f1845106a6402a81ec45113de27e468d8adb123a395c487888b0dc21b8c42b8f5ca037122c2468f691eba210c7d0402d8ee6196432a88dd018a0db4016453389161234228835307c2412405b8cff070e3da44f8898103fe02b430b89650a6640f27f3cc931106406a7e5c5d50da90c261a98acf14221094184842715aa27cc82f80691306324c4f189bb1fce18b47e5815103fe3f8283ac7a70f561fec1a450739a1e395a6edc3e11bb541c626e8642a0df343c1c35059a0a22cf2805ccff20164162836c5230cb541ae3188668a0d3304476e8c12a0cf000c047844d055d419613688c0a0c72f746238c4311ca1dcc46e836f06da2af40168aed195d418619688571179417e01080230715417603f88c0a0b736843384d099242123459b8d091d5219c20bbcd9f146d05be027835302ee05bc1c59059885207fc157505791c223945f1505588122b264708ac8a0a7189c33450518fde35c2827ca310a852b263568ac89c83040434c8e408a8b138c2a2504d86de0db4556504b8d2a3272565c8e1159541261f08de91eee32ca823c87f11061f5c3bc8c129a0b1d6c6824ffd969a1b52226c353089a3ff2822c6a11fe140865c1902119e1410e75990250da140be81786cea0832afc41c503f86de237271cc8f11c7140f6659897d1926257444585970bf940ee63a875f18c5210e30c8843117540e61b690378f02237207ac121015a03d281ac36d19a940ce2cf86c6a06301042b7502f83721b52816c36f06da40ae2d98aaca05309643ef502784a60f3a812c187013a00a2811c1870cb93bfe1a98efea0433fd4605501f8fca35c277fc44f1dfd4076649901b93be0aba80cc2af085537a61a9844f1bd1405e21482a3106940567bf8b94a027114c48782d708493da6246848b19253d261ac8f6888472b545678a250d821afc0a684230bea3d244f34b6196c2003c009801114f940462c986bea01f183c459500d9426024a590c10111e20f42003c59f1492015459080068347068c04a8150a01706947f44093811e024c2148a6d060e205a68ac35308a2395c48785cf1a2a27c40ba817f084e40261c389f3142909e61a984511cae243c2e7827913e205ec0bf80b71ade048a4f8c6e512d2) (q (ReplayFast.packedGroup 6 0x3ddc21290c9123e07fc7f34b118e261c4422883531cae428435b86dd0dbe109c6598a1919262ba4864430d98f62dd45a78b1708a20d4c62b830d15aa2b3c4f98593070e30ec05490de861b31ec5ba8b4f162e11441a98e57121e345442a86e30b2627bc60b83871bb602a45ca81d512c6069c38b81ab084e312c50a8f8513fe0c324b1c45106a63f7c7f48f952191164e22883531422346c21390c91ab6069c7f1409398f61c2c2448be901260f845ca859315aa3dfc4f98c4b0e1a31ec1f08b950b262b3c5088ad7156a2b5460b81d509122fa448d8b75169e2c5c385845106a6315c7bf8c4b0e2a341c5888627138a258c45d885510ae2c567ae9065089d258e3138b4f16ea3da462b8a590916123458b83530c2a1d6437786eb162a0b3c68485c500a219247d6876d12c534267b483531fb63d72028c9b906a601442e28649016a3e840a881e508512c4661d86e91621341e60b8b75169e2c5c36c907d16231d6430a8b1118c62c6642788ba9623052c75e8c748b272dd45a78b1708a2395c48790a1109e210463a859318c61b6460b848917d22dd45a78b170e16052c87687150ae73dfc625409398f62dd45a78b1708a20d4c20b8b11012627bc4fc8a1115b6395c48790a110aa21042b9859398ae1c44878457398ea1b6460b848917d2122c5ba8b4f16322c5c385814b0dc643b44be871513ba312c4788d670cf61b3c368810709de050c01c842903b20aba0a5cc3b1fe61b44855902503aa42d2049cc1709122fa448d8b75169e1c2c228835319fe0e1c0ff80a901262b5c5678ab50ae61c443868f691896164c61d8ddb0295164e5ba8b171fea2e5432d90490a4621546148619117515ce5088353070e02a47bb8c1709122fa4245848d16ea2d3c58b8c5721be30ec6ed8fa5016a2e540ea8f8518961c543138f69138a3e843b5896081273ddc2448be916ea2d3c58b870b08a20d4c72b890f1dfe21544b48f5d14ee1c4438a86e51896376c80a404da14e11441a98c17009a31ec58b8b4f16ea15cc4908ae315c2275c4f98da11a7a284c72b890f214210942138855108205d4659897d134a26dc2c983e107b62e54349869f189630ec0498b7783463ea22b9cb75169e2c5c2b983e1172a1aa4349869f1852312c61d8a178c4e11345718ae11b4234f4334853909b9113681e86270912247470888851116113426e80b515aa3aa4532457388a20d4c80b8cff070e07fc2b9869b0d0e1a7c6148c4b172a01042e8888b0c2e14e448e8d210ae11746245848d16ea2d3c7b484f989f226322b9c45106a630ec83c8ddb18961a4c5ca44f996ea2d3c58b84510d361a7c6148b95015a41244b288550c3213e44878e970ae5052e5ca806b83aa3e12026d0a708a20d4c63d806b029624845718ae113ae27cc69e8a131cae243c8508425084e20f442a884f1082164c1f083db16ee312c6318c75172a2fa4863877303aa0404478804d1f0a359c0548c5707161b6c0fe8d071875164e0ba835308a2417c67f838703fe2dd4659897d12d229444ee89a3055e018c033832b1cde0c147f4861b04ee1b6c02090ea82971214244814b07b20f8458c8b7718962fa45ca90c711e2040402683d1079a0db41b786810a9200ea0a5c48b08a20d4c80b8d13070e3ddc054814b15c234f45098e57121e2dd436c8eff10aa210480586db1fe5052e80b891d16ea222c442887f06a611441c380a919fe07fc6898489082e2d3c5888c4b17d231b47b4901f010630a470e8b95017602b48248c3b12c2215430c84f921be243c32c8c5715b21b642c985d081e3273c0178f7480d7429c63d845106a6285c1f083db162e2d3c5ba8b9503aa01ac4908ae315c2368469e8a131cae243c8508425084e20f442a884f10820a8c0ba8cb312fa318c63a89a5136e27743b9809313e2068c41a86270ce220e430589e709c607944cf82af0f5e0bec45940939b4218bc0a5814d13ce03c40f2867109c62572035ca1707c22e545ba8b4f162e114420b809313de27e481e8d1b15b624747088e57121e428443f888b18ea1b6441e884f21e201ac62b40938916123450b83e1172a2dd45a78b77162e0f6c1ec845106a6024c61d86271a122b8c5708ae51b4234f45098ab51cae243c85084dd0dc61b84420888b12d226144dd89a913c6426c36d90f30715426e31380b5213543ce1a981ff04da0abc46084290bd6068c3384d098c4e0d4c48e8e11110a222c22680a9016a0504754804d0aca137456a8da113ce19c42718d0889bb395c85090ec889b3da42288353089a0e2c0ff820921da395c56a8a5913ce192426e876ea1db1b8c3708f5c8127121450b83e1172a2dd45a78b1707b211441a984170c7243b462b862f21e62b8c5708ae513ce34f45098ab50eb6395c48790a10dba1b7c41e884f21e225f44b48c63111627744d190f5071602fc0018092a1eb07f413687ab1182148c30b8c28a1e718bc48e8e11110a222c87980a90276037c3358a631a7a395c85090f0a1e73da42288353089a0e2c0ff820921e2395c56a8acf13ce28943b784e70d7d43c636e86df1eb943b631c83db17d20f845ca83d921be1ba405480cf018a19541c581fd0412318c855851d0a4a2a1c58a877721da2b8469e890f107a21043d38c75102223bc01650ed98c62474708887f18ea219c0354a1788a20d4c80b8d13070e) (ReplayFast.packedGroup 6 0x27dc50889b3085203c438a8f6913be0abc0ec81e5138a199432c8655023a045c0628957181e1474556411792ae2e0a078c489090a105c07888e31d66359404d80291f02255c5ac40f1981631045ee83f120c501fe4f887111eb9017e228835300fe1aac34e86910d4e045c03e80f112422b8c57089f31b4234f4509905f1cae243c8508425084e2154420817512d226ec02f83e1170e2e2436d8b7680bf0d4c228905f02ea26144f1898119fe0e1c0ff808f055e018c02f8fe912ca1b6c35d8c2f211e3072078c35308a201f407883e1164a2bbc5c38b89142e2e12078c35308a201f46b680f115aa2b3c4f98d1b0296376c592844d1711052e4ab8c0880fb01f45ad8b6d061a2daa078c451121e210442a90a11cae2c0407882451cae1b6c228890f108242840788855091a25a40a589c3006200bc5928b3d03863ea4198c12104e726d45354245970e2ce45818c1d13023d740208a2b1116185c48e8d210a21045e228835316962c4c5b98b931872312461383e11bb6189c6f4804113ea27bc4e28ad515c625c46cf8921166e2474334848d09161ec42fc833080ff11441a9809300fe24845718ae115ca29644f98e211a7a284c55a905f1cae243c8508425084e2154427884102ea138c4b48985196625f408b89bb13c6294427c82450db609cc21182af1f12018c446830513ce054400280b5133e1eec870861b0ace191a211c9f303fe07941c5863d13cd09ce032806720ce0542122c3db09f205d4271897d1c420d4c29989f1110a425c2fe411793e60d4c228838719fe07fc0ba905f13ae25a44c28cb31346278c52882af00c6019c446832b060a3fa436d90eb118209dc020861a80ff138c04984f90b2e01fc5678d1b123a222c1a9845115aa27cc82f8e9b0916123464981170412213c7f2878c822f165c5678d1b123a221408b84890a6501fe5678d1b123a222c4428e1115ae2ad408b83e10916122424684510a66213c27c8245010201fc461424595aa3a6c104878d0ec2233c7cc89f306a60e2c82f8acf144a284456b8ab5192609144d08a45084643ac2e59032848b3a6c104878d0ec21d8c7cc89f306a60e2c82f89d7192626345148fcd139e02c4122881900a60cb428688c30ad609ca2cbc1170916122422883531cae243c8508855109e210427c8cbd09c6165c36f90f1130a25f444589e3123a14cc5718ae11c42284c84b82af085217f60a686bb12ba1d9c4f3459789121144487884f09c632f427c884110aa428472b8117091612342cb86e321da40f44b489851376278c2fe48b792ae303a2fec88b123a2b9455a8ae114262b8c71083530a66425c157842902a202d41c5826904da1eec2f588c08b2f138c65e84f906a627c40bf81750a66221448e8ae315c227cc7108a130716425c2148597203914ce82b83d90a65165e136826907b2222c48e8ae315ca388455a88c10bd61eec82b85339212255c7c3411789161234228835309f232f4271811715aa2b3c4f98a11144a346c67f83871eee247470881ff1116324c4ef82af085205c40478cb31f42258436e8f732021138e4ab8b66822f1144487884110aa395c36c90a109122c0465e84f909160d4c0788f5d12d226044c2888b1346273c4f1891d15c62b8457289d713e636845098cff070e402c0ff80a9201a1b6c4b280bf0c6a165c29989e709c61d9c2fe8245117209dc08b866d1ff23acc2b9c957181513e64ab8b308297114472b890f214221040788855091643b481e888b20163e3c48e40f18916122424683531dfe05d44fa89ef12e2284468d8429123a221444588b702960abc4f189e101e201a20a5c1ff03c209c2049c957182901368538451009a31ec58b8b4f16ea024c0a5857309f20f845ca86a90d261a7c6148c4b18761c5c38a82a7854e2b3c1848d2a854f189c22883531cae243c85086e30dc2213c4208969130232cc4dd8c9321922b8c5708da113ce284c2128427054e05440d180050cda14f44cd457382962dd45a78b1708a20d4c3868b1118962b54349868713e62e546ed8c3a89f3052c5ba8b4f162e11441a9857315aa2b3c4f98a111a36164c67f8387084e43246ad8c3b03fe069c27c8c928ae7052c5ba8b4f162e11441a98e571a2a1b8c370859313de376c4b18b950e2e1a4c625414b96ea2d3c58b891b0ae6052c1f08b950d521a4c34f8c29189630ec38a84dd15aa2b5c52c8ab520c241f470a907f1c1d174605e8f5c8ae7122c2468b75169e2c5c388870d1ed2262462589bf0d1e1a4c3438c29172a30ec4d88d0f09b9052e48d8b75169e2c5c228835302962b5456b8acf13e62ad45088cff070e3ddc0ff85731876376c7d28b950d521a4c6148c4b0e2a406a2b9c6870ba21c54625414b891a2dd45a78b1708a20d4c72b890f214221540a584dd0dc61c544b48c4b13861a3c34981c318522e54186c0bb1bb635bc37c414b96ea2c5c61d869b0d3e30a45ca804104f1024e3858093061a0f841ed8b9517d2052c3868572829731ec1ed8be907c22e545ba8b4f0e1611441a98c571efe312c38b871502962b3c5088d1b084e247c0a183091a5a30ea0a5cc57182e0f845ca81d516ea2d3c58b84511cae243c85086d910aa213c420875918c631d430a814b0dc632cc870430d812631ec5ba8b4f162e11441a9830d0e221c4c5888ad5159e27cc5088d1b19fe)))) (q (q (ReplayFast.packedGroup 6 0x14c4442870b0ad641745b78ab31d363a1c5b68b750b27238c345867a8ad7164c6b6856a8b2700d4442875d109e2acc5588aaf1d3634f468d8cf90f16345c486890f123e0b7c28381810a661136659844c8ad700d4442875d109e22ec45e86190ace1e2c5468cc91a362b5c48f890d121e14cc226818105b632ca299c885109e0c2c1808d75153222f2288cca9138a0ebc1d6876701c2039464b44ff88a21b6c1c38d290c8913761fd8d8e889f06d4085444d8bee108e0d68c92861b0ebc18583b0861318c429a866c85a709441fa829c854f196432d81971a9109e679e8cf484df1ffc023858a84db1d9465842458f3e1e842f241ff91b63cc20f2c011002600e20efc1d50281060e3888d8482f7256460b416f982e256402f411d8d021834688411789ee195205bc70d188501f631486c080c3026c014405f80020132028c1dd05a60aba026cba112ae2eca018c88b0a723992017c38b1fba10a2016c1df041d0006853804d00be024c016802f0d561a7434886a71ada0d4c228807d00020f845928b8717122e1405b87170e1a0a9a000c35308a201f402880b700022b5456789f31422346c6ed8427123e2c945c481a70e1a0c22000c45106a6395c00086db0dc21b8c4f78ddb164a2e2438b8962805f32f4271802f07b20f6c030845106a6045c104884f121e2b545678e9b13e636845088d1b19f21e4c3c6838b084e432448f8d5b0a1218fc3ad81a710fe047401a803116862cd43369058823b3f946494117805e0f641ed806108a20d4c27c811715aa2b3c52c8a111a36109421390c9123e356c0d38883110a0c2464986b70c52279c0f290710edd045e01783db09f20f641f080610e1611441a98e57121e428458886e10dc621044b48055196625f44dd8a53022e1c5c38a86271926223419590c915c62b845728e2113ce284c55a8425084e108c1828151000a267c46087bb0a7a186a08bc11712ae42e46054061997a138c27c845106a6047457090c9123e356c0308209109e243c56a8acf1d3627cc508878d0716109421381e50ec2069c0478c94823b11441a98d3d1426395c48790a11622109c42a806782ea27c2030c88520ae255c7da8908805f138c0178cbd08a20d4c030811d005e32f400089ef00cd000672b86e321421b844c289e308a2243c42086db06a6284468d8593084a432400082ae80cf00bc72b86e321422c0465e86e112d229ec228890f107a1b6c030835319fe0e1c0fe863d00ce3fa44b18719084e00d40188a151b4219b2033c1a7084e285450c89e715d21d6c48f8957181e3ed43d3406180ca018403387111fbd00be65e84e3005d03d60fe8e58805f11441a9802f01ea047656a8acf13e6284468d8cff1eee109421390c9123e07fc0d38883055e278c27c806881eb114472b8d150e1a2c4459c9009167900be3888d5b1b523452016c09300be11441a9891b005a1aac34e86910d4e01f401783e1170e2c9457780b709ba3da456a8ad7159e29644f98ab51422346c83e906102f63f6442a85d0805f0d4c228807d1ada014405b80f513ee27e44d98adb09ba00c40178b250176047a07ac48b091a11441a98ddb1f4a33fc1c38f77164a07fc05a90ed09ba35ec27f40b78e2a17dc2f68dcd171201046ed90c50ae101461a9845100fa2e1c59c8c2f183a1c34020827915aa2b5c56789af13e628ec55a8d1b0b9900b602f891b012611441a9802d01ea2b5456b8acf1d3627cc55a8d1b20be0144104884f089e417485e906111763e6465985ef0a12294430d405186a6114407a8ad513e6417c5678d1b14222b5c55a8ad9023a122c27c84e302f6215442b8841016e01443888f691eba277c05e816f028e060a028c11d01ea2b5456b8ab5159e284468d84f909c605ec42b885506a611444f9905f07c2246c38582450e2a014458a4245822e255c8598b58816f1c2c36c86db016d05ee1a9845113e6417c52c891b117617bc7b4907d00a218a40bd8ecb20c209b42278cb282f717143214051891a122c4c98a7f131a0d4c22889f320be246c83e8f6914b21c6431389e702f6171402886491f5a1db405a896482f70d4c228905f20fa4184684405180a6014207ac451121e213c07a411d9236122c2288353160232f427c84e301ea2b5456b8acf13e62ad45088d1b1f4a33fc1c38f7703fe02d408e817b117621544208f5d0e22402a0bdca59091612342f784fe823b0d4c22889f3070e02d47bb8fa50db61b848058fad1fdd03d638584511cae243c36c86db108202de4ab8c0f16b2304c60688e50ee601fe46e902d0d9d00b6049805f00fe138c27c891b08a20d4c0168209109e243c7658ad515ae2b3c1968e9b13e62ad468d878d1f32417c1c588bb0bde17147b48cb301623f32016c3e107b2246c385845106a6045c0a580b715aa2b3c4f98d1b02f61c3407890df0dd202a41c5826d005a3b2a05bc14b08a2395c48786d9005b21044ab8485082e303c5ac8c1311ca00b203fc05f1236122c244848d01261c2c2288353160232f427c84e3029601fc56a8acf13e6346c67f83870152437c07887110e1a3da44c48983137e26a40bd9049016e21540e1811d01e905ee4ab902081eb26bc07a411d84de3b2a078c957181901fe0a584e309f232f4245870b08a20d4c72b890f21421b6441e8855108201fc0b686df1dfe05fc0bd817513de) (q (ReplayFast.packedGroup 6 0x3552188c48f111a0cac11a8310a22313dc3d2510f845e1f6a886c141027e026c0894db189ee36c448647dd91ae1f72885c8ef11b944263dd830b123d441e0688658a20b16344f0858ea207219428d88330c1e13d2880c49721fe061c65150ff87ca0e7284dc7e7213511e623c886aa1fb20fc40d5091991a424287dcbd5180a3a545fe4fa187a63e841e850f9832a33bc00b80d6a1ef0b0c41c50ed873e0e6c0c990eca1eb0d941cd90f388ce11a402e50f186ce1ddc1cf839b0f4e1ea40c985e121db0bdc02e4cb58f02209417a8cb510dd43ae25782c1115224cc46b8834a1c30b0422083251069435e22386cd107121ce1808872a1a71fc468f50cb921a244442a845512f9431e46c84430892065c174805c95cf100420180489497292c5734ddf907e377a862c7770f5542f63458654a173178c0cb805c9f0718d47c14f4b8d8e1afc0d281751e9542d632e87a3074142ce12787d696cb2d94008800f00262a2a855c6e91605427e1b4877911b20d9c57a836306ca07fc2ec84eb09de1f543ef825b1a4e426e3f6887ca11f00940118792a0ff23bc3eb87d50a96095c01e4f779eee0d6c4b24b5d96ba0044009800f14e541f60c9802884f316046774009801209e283cc00921a5079600481e490e300244384aef80122bba2e8c0090ba10a9e00482a69ff700247fd4fbb80123eea7d1c0091f453efe0048fbe90db00244364f3f80123cfa037c00900dd01b6004806c8073002401c4af980122be2038c00900e100ee004803a9dcf0024773403d801200f257ac00915e91c0e00487028e030024380486f801221ba42fc00910bd3aee0048eba88ef002423b46f780121bda65dc00919750176004805c996f002465b486b801221aa65cc009197141ce1a889c4a0e3065c0c58444892b0f6c24a50678bc214a2832c69b1fe1418e386891ca0bf1a8c01450598baa16d282bc2ef045941260c48168a07b0b9c162502d8ef23c3a211c5ed084540861ce83a10802089a80fc8ed0fbd40760f082428ad7142c281856aa03719b42fb866a860708dc18187b69d170fb424b8e8aa02f0fb41e64a5d8176297280ac10907a140468398cfe801b1de4452800ca01b06d40864a938e1a384252ec50915262972805c6df1221402638989209ff31c546c24fe984ce006a67dc62f1fd129761048a5d11a233ea7f9c88f123d3fbe27e87610f1d3fa6386866a9fcf21fc41a4fe58e1a24827f1c6a70b150b4e3f882d29fbf1b3c7eec61110653f6e0e181a1833e06844904fd9862e08b27d2c3ef0202353a7d0c32104b93e56191825c9f1f0fbc0ea84d49f0b07343ac4f81910222f27bbc35d0c5a29b27bac4fb19593dce0748fa89e631b6c4884f238c521b6c3224eff816a265275ec2c108913aa64e782429d2f0c9425f4e6f858e111a732c883123d39660d881129c6b1fc44844e139242356c6c649778c52378c3868976936308e44d84a5d84122972703c88319d137a612d87de9127224c4c44ddb8bde186a6e6c491075e06ac4904d79811e053a6bac457213d35be3b987aa9a9339445ef4d2b8dc224320efc6ab03bd130e1cf84c3074134a626d859c9a4328141d84d1799520ec268ac969143a116a689c1650da1342622f84409a0f22043b28d3699f3254455645c58b8a171c70a464191b21902018c715006133d619d832696232c443684b5f849a127c1e646418d2619fa006c2c11069002e320838880130034005800916be2a1a65ec1bf03721112658c345054132ae3b0876312b92dde14e82a1062a08b252ec50919f60e2446790d68c9729743254b73910a3b2a139c273023d2db6480875895fb2bf41c34b6395aa243a5afc009001600345adc95715592d2e31380bb1c2629825a1c93f15592ce6285850319592c964e28ace962b1d9473c4b118c121b52581c6870cb12c061058e0695df219c432805c95d3100c566c0d1073921ee02c805710f52a663368e770f7105de29e804113ca05dc2b84a7b8a7e150464a4a17940a23524fac15f0da92786274855e93632a6c3db49a991b2110c22482e90905268622182e9089112561a8875d1c6a08e45468cfd19521edc1d883ad035212524cdc1af0eb1258e18281e1055922e611087a6822f1d6c08b878a90332a3c55847b19d3627cc3c688d107091dbe86f86e9204a1b4456686d48c7f0fac4728d01079e026c255810c8bfb432c3c545d18442219c432839b073e064c02e45978ec60d544f3456b840632aa299c4570a1b216c48743ab8ec60d545364267909e1d744428267123e24740d6853307561ed46ce8d791536388401285cb151e34f45598cf9121e417445d818105be25f42f784f99312136627c8b4e87572214133891f0a66121448e875d109e00d42b585f70b2e2acc5588e9b1c4234f467c878b1a2e35d4486890f09b208bc2e5818105be11342868a310a86198c1d5450d8b9608bc0ed848514522584286862d0757279c5ba834f07560dec5b18b5f11ca17361f583ce889b00d42264597910a099c48e85f70ad600d448f8533035a1d74427905d1176262452785970f16332456b890d0b8e186a2cbc5f70b8a186a133c8850eba213c5718ae115ca3a6c7108d3d156a33e43c58d171aea099c486890f20ba22f416f85cb05fe06044bf456b910a1d74427856b123a2b8c5728e9b156a3c8c3c5456b8a7a) (ReplayFast.packedGroup 6 0x2da457350c796d2431a876cb6921d943d65b490f4a1e32da4878400996d2002283ccb6920f107965b481e490e32da44384aef96d22bba2e8cb690ba10a9e5b482a69f772da47dd4fbf96d23efa436cb6910d93cfe5b48f3e80232da4008400f96d2003a009cb6900251c0e5b487028e032da4380486f96d221ba42fcb6910bd11de5b484768def2da437b4cf796d233da024cb690091012e5b4804a8a4f2da4293405d96d2017265bcb69196d21ae5b4886a99732da465c524d85c63452925cb691f46003c0098011007a1f62924cb690dea1bc402e52478d1a196a922c39f042600e20c8c0d103221962897c75f225d490e179822aa4831dd43bb8a86a00b2da400990049d632da439787311d6148fe2f085e30cb948f65b4822111721ea42f090eca47733f465489fb11a20ec291cc8d7244543ce5b490f2a37f0bcc0cb847ea2d70bdc17a83a2a00f2da443588349e1319ec342869702151ee65b48013200d17e65b488ef07a61f6c8df87d688bb062c8ee43858cfe0c0e04d810a84e306fc78441a9891230646e58c0282fb0f6c11c875d04121e3c5468a9719fa32a44ba89f922d61ee41d683b1060609c41c283890bf206a416d817d1312117291bc8d911b61f6c59392358646096a919c6590cba1a6c294523196d21bec37f805ca45f0dbc00a8d0107d6026c569522d8de21b52915c83910660c7c162522996d200440078013010d489e41988370f02489618e82c4a4472da42918ff10f4a1ea458585e305ea017271ac8e11c69488629e8ec51cee19ba90fc60709de16d290ec0190b5e0b1a90dcb690b56017437781590da1265647087f10fad05166598961016605144ca4d0b8fe6342a90cc10707ad485e10a8f38a42b01cc03b855b2427005c08651dd836a4772908c18d0109483e4208bcaa41b06fc905c1b70da148260af8446a40f0aec41a52058a9a19ea8f3c1bf23cd3dde7bb83ad075e29b404681e312b935e636286bf034e35e2082c10500d9480e0dd80a6a4032b8464f51ff89120d641da51fd9922233c74f51fb9c8624328fcc267179937461268dd0a3ef092c14e51f58d2219ea8f9ca6d15c2248a8f8c2f3088147be38b8921035219c28f6c53d23d7223c6ce51e996d216cc2d5815f02ce017465a806ea3cf1c745b051e592ae2ef25a0c75f1681371635584091b89478e29e8d9ca3c32eec1ac8bb8973b175c2db4b25964a2432575caeb1739477e36b86cf031605a28eec0a102d1476e48691d9982a475e4278c0ea3ab2f345e08bc91d0e2efa8e9cb69001e07928e8c75d0f15473e07d80db0281473615e8440a3973f5471f51c9849a0f3a8e3c193090547165b480110026003c54451c38abe47062c5858d0bb614b28dfc1bb0a4d46f602382a0a2c70c8c7d15103821219fa7d1cb691f45289e4678a26892b213c24a416f86ee05ba000c265000113fe31484fe80bf246402f4ea38efe440a5a5c35116952d1640a8b4496130f747514b0190922c02457c36f16111f765b4818700b91f663ee87d8915b22b403b88ae9eef23447bb416f84ca05ba000c919000115ae011856a94f700d453d44ff86a613fa02fc37700bd440e2d091028c7f0dac31f4b4b87ba2d2a582c4ed160943f63af90fc9e6718447994dff8eca37fa6efc75f1bbd108e04084229f7b23b47de4f378efa3cda584c8f1161143de3c090f696bf0fb45af481785ae205a7b0c7751ec13f1e18d8fc6a237181c8b1479b8f36446a81ec1eb2079113e050844ea377162c300858ea3732da4008800f002629ba8dbcb690022003c0098aac9b4b36948da500d814240328dacb69001e004c0088af49ad72da46b54fa380223e8a8d9c8f111b946c64da8a5ea35f23941fb9076a35b23ac73951ab89123d128d4c01504363aea8d3c37111b9469675586cea3470e4446e51a186ca36528cfc36311e204041f483d2a33b0054014519ba32e23728ccccb30845465e49286cea32b114457e519381a246461ff839ea31f1144487518d8442462e1fc839aa313239c46e4d2f83e6096a690c22f1a5d2a8e6908aa2a30f1f8c4708908a30b189c74f518383d6089a8c0c46b122d45fe3518658a2fb0b0c41a517b84920f3a8bcc01501b545de1ff86a301a23c528bac351076145ce072812083b71d8c0ed878ca2e329b4531450d88a614324e9c9d3076145be00b8028a2db391448f516b8eba1eda8b4c8470ebe37d43c6844b03fa0e6a8b3c1e9044d4596429897ca2c713bc1a6516184c60a5a8afcb37214b4294571515d8d3e391a8adc8f11d092c1628e8b04a2b314f47265157916620d28aac01502d1454e49081a90cd5454637189108a0b1b842828642a29f0fdc484514d8d7e24342c8883d1065452e4468f16a293039c38b866aa28f215c48782db117945161f68e2c9aaf367c68d8d56a287086c1d04db195c62b8452c8d3d1b62190a8a0cd7b1e4544fe06b83a08bf717b42fd88baa27b16cc367513b808a048a644c7e7191144e64778e84a26f0e7c04d8eba89e313c41a651358d1e0d32899c4f10abd44c60b38446a25f211c3c6512d8dba2432895c1070d0944a646d88d707da0f42648c84f19213a764208e9ca24f1b6c486512589da14b2891c1670da9448669e8e60a23f13b4294511d951e298a88dc4ed20cd44661ac8fd4a22f18bc7a88fe4a22b028c46e51139a36))) (q (q (ReplayFast.packedGroup 6 0x48ee26289169c0311f436a4cd580ee0dc466a8b11087a38043bb87a10ff21f8498f4e01a6162c44218891719aa0dc400c848509ee4c9440088030fd214a402d85d521ee3294367870b0e5238040fe81ef0056237457488e524764ccc7568e9b1c421e3c99b523b985a2edc63c8c8518ce313c6388bed173214f45a2823901d20f7c91d8a8c9c031b3c39487e90e1643dc4018b110862245c1b88077264e235c0fa89551c014cce57189209c031fa47568803100201dc03a8485097e240c1e9839b01be4ccc4908ae31d36388499b93351856313463b8e0118dd4cd67569334a66f317c6218c5d184214f46ff53358f1e2d145e58209175d4cce6168c85189e31c429e8b49223a19ba992cb1108624c943048cd51282320c385848512422b8c74d891709ee43dc5a0cc7518c62d04640533187f62b32992ccd5162210c448b89410032121427b86cf0b4616c429487eb263b320c63a8c6318da32047f98d8116894c5e98b891e9fff3ffc63a531798be223c62e530b8e3a335498b87f7263a231c985530792422b8c74d8c75168a318a1e3c8dd03f60f1c4794cd586e201dc66a8b11087a4cbc98387770f421ff499288dca3d708e44b74b7b880249825abc40107352d4e58f8c7f18d631cc6308c49265247aa0becc6516a62de46378bb517d62f441a8817c892b2dec5ab8bb718ce31c45e9849517d94cbe3be8ce4962b31fc6358c732652223c58a532d98fe31ac4b78c72a65714f4603532998d614f4613532786e21b5446e843d264b2394991c26103f53ab67568c5f0eca317298fc1fb04c20f1c46e4cd599aa0dc403a93070eee1e8498f8b110a46149421e843102be23740fd805d0f96496c97d82f926430d04408531fa60e1e843bb8cd506e24c7c39486092646237499086d4a6471ddc1b888dd0daa1f2c21e81faa63f4c1c3d0877719aa4c7498f87e506e22374368932191e610f41e381faa63f4c743d0877719aa0dc400c83492616175487b86d3115a10f43e381faa63b1e843bb837100ee00648ad88dd0d9e1b4447685a3087a0d240fd87ff04c14c1e66a801916224c542d186cd0bfe14a42c0875909924c1a98dc921263336043c5531788fa4c5638e86cea62723cc46e530987360e841ff80d6a4eb1f2c46e525798fa321463b90d118c933561b8930911be335439792572612237c24e8371002a2c4421e843102be1b3c46e85a303de447c4039274a62311f43675257a622168c92b53118da610c448b530f8efa2372986c92711b94c2e3d0877706e200641a485d50bb61b4c309843d0aba1f340fd5309893a305a983c5a306e20054368843d0862057c48b895b11ea1fec40388dd03de49d2982c5db06914c0e0389004a60323b43404f93917a22ec487890d0c32060416d89f08b8f171c4f845118a2227142478f929fd33fa451152ff8bc620ca904d0f324114bf60dd81b508914bee19084bea5f306d40508112a5ef20fc3af85fca5eb31bc36d8c52a5e7016402d8480a5e3050479a8082a5df08841fc83a2a5db2a9c54d52eb8ee24ba6340867f0c1a13c2973c23711221eda951c0112545472e3b291caa5cb2c4475586d4a5c73854321862918814b8602e92711ef14b7e10991f6a5bb177c93852cd8d364b3296dc8dd06ce0da401e52d991b60e7a96bc21519d94b561b4836725491a363469106a5a708741d152d181a2491a7adc7710fce1f5a0a3c1471eb54b3e190825a8e6b1cd43998fa2a59b1dc43f29222a59700ec1eb52c988a2463c8748426a58f0db403652c587de0f32961c4511df148163449204a583012c14b52bf896612d400952bd8cb62c2c014412b8cba04ac32a52b98e7e4ae295dc7f30a96328295cc7390ca94ade9188659251200a295ac33b052d4ace07e83cc89ff02ec5f784ff18314a962ab803ca5434a8495252b1a2c61f6a644c77119114abe08484a107ad4a6e2ac84a1093e4a6a956c5570fbd4aae1f68dd6a553125c22152a78bf24512952c1bf0c220c94951c00f00262a12950c611037e0c94008529f86820b2294ec4a11ad60d8c1f2849f23a60f4a94dc01125254a6645288a323a527264e48980a52f16cc915529586c60f9c71652938aae1564007803ca523004c007801115794a3e1b183e71bad4a3612c8fbb0d0908b614f829d05da08b28e4c36307ce4722945c05d0a4a1952944c059031a4a1e0448758a50b1df43bd80389d773aec06b8057044d4a0e39f8658a5031a7c9188658a4ff088c87687aaa4fb153433e4755810604f43aa8136a4371c8490d527b880a075409d527986d20d9c5424895862a0d1a449c895112543062e290c09cf7223c73d4f79819a0e726ebc25111de0f4a341c6a906c623c48cf81011ef2375c3418d6aa4ef1b6c362527580ee01d402e816b0b6249cc1a5887505f149ce46688cb05f149c6239847100b949be75990bd0326178402e526d8da21b3c0af926b8b560172669c9ff13ce1d9c669526987ee0fd4024526788da3c1a932c8070d420fd44845263842a1ea24b7c88f12de2f7a930c21307353d963eb8f650fb510765718ae1154e279c20e881ca4bf0afc008525d8fbe1f5c3f2855aa4b7095c1248810a4b3118c230805ca4af245c92ac46f24a711b402e52518b2a262a927c497079d45fe15b844096d303148bf447996d211e265acb69196942e65b490b895cf) (ReplayFast.packedGroup 6 0x4714541931b144542063458ee696cb3aac275807095ef2bdc9068b6525ca0f1c840858121264dc25b2caf7241a0b24242931127162d949c384c1234a2d064ab84f70e162d029c3d20d09ee127c9c39392a7370d8c1cf5393a72648349cb8eab0bfe4d329c7c687271d4e6657193379d3638843c59336a72f4e5c36951ed98c631d46408c29189631b442391eca72f0f1c32c531b8ebe211c98d4b65a7164c4457b848509ee2d949cb895526394e5e38587e916814e4e2c09392a72b0f1c9725393a1261b3a9c7c8f10cfe19ec8e981070aa600f29c6c57727054e2e57b920d262212f48d2873f25ca0f1c86f51a580ee46929c1c4e90ab54d96050810ca6c331dc4478c6ea62324ac57b8b65a5ca06dc1e386cf0baa13ac9a9852895ef2bdc23e936127062bdc23e8cd5059212145b2938b271a4c449c7939126c937a63f888e11bd14d9638584f726ca03529c7d38b262211f466a938f27231c74009538f81aa1fbc3c18e8591ca3a129c6caf727064e2c23e880101aa13b436a843b1cd94e2e23e8cd526221c749c4c00f20094e1e385871d2546004c0078a831446434400d4b6588fa335427b84ad194a2d94009800f238a03545418a23108e2cfc5468cfd200a20043f7880700361ee48dc9385847209b29c1caf708fa0b2424284af0daa1b3c0b38431087601bc48b93829bd727fc6f58be8a70713b427b8bf8a69331e463f935d189e31c46168a8d19fa3b125fcc70b1cda2d069a48b4095ef2fe457b4e0186c6370a57bc47d19aa380498a8af6a6f71b5457bc013001e2bdc2964bf997f248ec23e86d50d9e2fe4495807326b20f5460b87ef11ca38dc9b9d049122d4dbe0c491dc97f301cc23e82c90daa4d64367870b090a13dc9bd892b26de127c5fc93658fde201c9b24bf98e16121427b84c7263a01cc9ac87f309ee495c58f83c706420c9458e848526e61f7c46c8ad3190624845718ae11d3634f45fc8bce878f02741e35373890a13dc3ad8c8312422b8c74d878b18c54dbe23e86d50d9e24ac03993590e16121427b895b0fde201c756936f12422b8c74d9372a703286446a537f86b24df63138d06a6f701cc9ac84f70fd620049bd537981424de4227537b890a24ac98e5379878e05029b9d3731bdf319463b8def18f94dde58f890ea6eb099c63d535d969232129acc0d50a5e005c57b53198afe176c297530780b2016c23f4b1d8aee13a406a42c9859248340088b1d26324d7498353198eee1e849b55307963a0b249068011095e4b9421889171d561b3c3858371082e12a424c848509ee4c1c997936d1d5a4d64401937318ca321463b8c7d124220fc98c5373963e306c4908ae31d361e2c607535982fa306c490935915c63a6c99a536d920623d45915307963a4b94218891705923aac367920d002212bc24c848526da306427b870b260e306a9b6cb1d05924834008877d26d612bc9728431122e3aac36781fd0e161214640936398c6320c63a89211b0244ba58ec2c9163a4834008831d064a4d8c3bb883526da3aac9b8c73f0d9d48866158c7718de313463e8b9717d603a491046738ce6156a9b1d35d26c54dbe60d849f1ff94db600a936ca6c701cc58e801526c616049b6c659078e4b929b1c07300320054294805902d24b929afcb1f26c631929aec78126b52c761648019163a4d743bb87a126be4dac0088165037e1b4c75585ab05860d2441a87e50fee22ca9b5c37106424da615e81faa6bf12bc2588010a6bb2c741648019090a13dc23e80d521ee1b3c0df8011093212bc254935d26be201c400936126cf1c2c9b2cead1ffa4d644908ae31d361e2c58f936398ee20fc63e535f837e0044257935f26c3245c21886d4a6bf43dc242931ca6bb1fbc60b53599756317462f8be11fe64c2e7118e949ffb2edc6428c7118f231fc5f68b4904722a3467e826c963b006400a8b1d0f2e14b423e80591ffa1b3a58ec2c926162c743d087ff0ff61fdc9ac8eab26b600440df935b241600429adc325063a20d29acc6cf037e00446b5831d03f60d9c38f935599062ecc6008001179d2c7600c852d08fa016458e5349951a346c4908c82a61700641a480590baa2c7658e8cd5837e06dc3694b1d802a2c72164ccd526160b242c08075002a2c441e38658a53f0db499f80d3042e01721e3c18702d10b2666a934926aa1e8438e8f1f00ea01dc260877726ae0db400a8b1111ba05a447288f100ae0b241e3413186da204492d929f07da0f4c02581270262196294fc36d1022496c1f681fb253e0a5a9abc36d22154d5603a8cd500320054294805902d22c426fdcc4f18e237ec6165349a616335403b8075002a1cbc3678b110b4605a40c3934926a7160432c4d8b86a6362a5fccb1f231e2e7c7cc8bf8a6930064294877726914d464a284b6a69f2f245e18bcb1d8a2efa99cc8dd03f623ac130530b99aa01dc03a801926161ddc99c85a30bfe18241a48581269212f49a6c4c90eb14d2e478867aa693249c4a284b706da23729a3c13d027e063406d53458eca1eda9a1cc390c4e31229a0cd4717254ce666a871d267111de23b8916a67f49c499ec3e507354cee5fa862717e54c7e1b680190692496c98f533980ea006400a86d3264f05a402c8185069216042bf8758a64b16042bb867aa63f07ec02d82c8a617335403a847d002a006429680591639)) (q (ReplayFast.packedGroup 6 0xb243d0851d0a4a24ac494d35b090a1b443678e7b028605a42d8808700ae06249128917106a2a2443f8929097a1304542800916c2362c5098ae1123d38ce3fa8e3296d312b420a879726b60b245b481bf1e66004c26287fb037e003c0098a8696d312b420a879726b60b2489e84c50b0215fc9058b691cf73c7c0074b698eb2132455644c5a76639ec1a44415882a0b242568f43241a11dc5b48017001e2c4430883c726a613125b4c415059212b47a1920d16d212f47b7851500e2255c8024f6fa1261b540b4805900ae447c9154b69859212b47a1920d125611da262d0911ede14a223bc6cf0da2424c1e39352882b0b242568f43241a0c9418e831726b61314646909111ae236c3bc85ab00de16045b48659078e032c368892b082a201c114895712924ea220ac659082a11dc60b4415882a0f544ac922798c6320c640937518d9105604d80cb062e0c74190849f07a64ea414784149e8711f466a84c51e861b3c7998611224a3dbe02d92269e8711f49bd4e7b80b648aa262c3251e86489a256c2c9095a13143cb84851cf61474972866902ce10ec46e892f150e1fd43f187fd11ca4e9273dc2c9095a1e842628e7b270e1e5c2428f6f0fea1f8c3fe87fb2766448c91d8e85274a004c38e8668a74b2a2c5428a83003612ec537934da70a4c6e7118ff2a623239446e523b893a4c427b7c2c9095a1e842628e7b270e19a469c9391150d39ee03b831d062e3aac89186d500de10c40af851b1edd34e6007860922452d065428ab7157a2a0c5408e7b14dd19a66658b650d9d1316334923b0cd2255c2568d390a4a14745a08669270e1e84164848526364d34260806f245213143858c8312422b8469e92c3980231d46408c7b25862f3a262c4ad0f4219a469c8525059214745a0938726364d34260806f00ee3aac18b831d0da60574262805ca69b148c9c38797090a4d349d2871b27414e9624f88ef27754d362918797090a4d349d088f115ed4d363cb88ef15ed4c6e4ac8668a45349c471dc3691c7500261b183e500120e6a262c4c505f12a8663a8c2918da2ecc6258b950eca223c29e80411541479e6128baf18d2311c9d28b909a732d043349387095a1e843cb82c9090a34e426080771d5648a43fa87e30ffa479c46c88e30daa050c1e384c32635479e57b91e70e362eec9a651e7a70e130403b8eab07fa13148f353aba686189c9d5537f98ee2fac6378e95176933461ed8cd0a69b301463c8c3f18fe2edc5e98c71189e2fb41a9937ca6374c6c5ddd34d17762f0a9a6ceb500be2ff499d8bd517f62e7c6838bfe97772f345dd8bb917962f045cd937f17914c6e6028c8517a64e4c964c353259148a65a093871a72130403b8eab0cd212b43d0922911b21b3c36a83c7098625649aa87e70e3623ca914cb411a724e1c2608321064a01dc25682c9090a4ebc914934d0e364c6a9a6c7970fca1f7c274871b0ab54c6e98d8c82a4532d049c38d39098201dc7558669095a1e8426284c723cd39ee3138e7aa3cf0e8c1e386d4a1f72fec87d8b9e9a732d043349387095a1e84242849f1a72236447288ef11e248a49d087ff0a421fdc99f91e6a4534d343674d398cd2127c5a09387095a1e8416492290fea1ff49d791e707e20d8c69c52298cd2127c5a09387095a1e843cb848527621c6c9da93b72776479c3ff93a0a3cf1c748f392a300be48a29ddc71d277322c48da53b7895a19a49d887970fee4ecc24f938711ba0dbc36a816900b24e441a453b586c60f9469c534d9d5617fc9d9858126994ece2ea84eb06914ec625682c9275f1e5c57b4b41895a0b243cb89271681469693883a096831c7c57b4669a70e12b43d08797090a2d041ea84bd00ee3aac8d2870b0cd2245c36a844b0312050c1e3816906de237473683bf2736306c4908ae114264e9e6008bcf06a6109a334d387168212f403b8eab05920c5c18e83d5095a1e843cb86690a3a149403793a9207e0efc36a939b02ba4e9a9d4c0cb01924e9e23d8f6f85f20172334d387168212f403b8eab07aa12b43d084850cd2239447788f1077e1b541e3939b275119a68d2870b270e2d0425e832107aa12b43d0848509ee4e9c3fa87e30ffa1fec38d8f6f0cd12c566018c8500be2f42334cc091cf224849d68ae30c4e2c546d08e210cd24d3c608853d00be2fc29d6cbf500be2f0a7b7cd0107d60d8c06f939b073602a422593ad187a32146268c7d18563dbc63753ad981239e44908ae315c229646d08d3d0c8e3ea44879343275721046234e7998f230b463f8c4f18e214f43138765110239e29d4d31b18354e9e5a091a5095a1c6c3cb9387097a0c941908077271a1f7c24293a10fee256a9d2c53d20614e8e1b1913707a546969c38b41234a12f29d0cc8318ea30a46258c6d273f3fcc29e8e231bfd4e765fe884117fd4e4e63c884118fd2d064958b40a717304c6058c0718223b1460a538780ea3aac66a531b9876300463a8c4b18da2f3c1a986271ea31d947a88ff297f3304c7f98c1096832d0436886cf036e3aac03b84b6968312b43cb82c911d62bde46e86d10d9e02945b244ad8592121457b92e502ce10c448b8b650d9e12b424e8b40895b2bdc16492e502ce2d943678431122e10ec906848509ee12b498d84bf00de13b45fc531b895e4c4665291b6895b1c2c24284f7095212b438e92a30026) (ReplayFast.packedGroup 6 0x13ac36c848509ee4d7c39c892d27923ab4256846f18de31f46428ae11ac54f2649686d70876256c24c80130c264f1e3e188dc92e7318c63a875f12e54f16476867a925b1b5c21d84af0026184c49688dca7871e2c6648a8f15ae2ac445e8c7d1d4231ca9e0c4af0e5e004a9ddc6d70876237244ec2c90dd2227298ec2bb1071227644e86ed0591227616485df0a5e1fac1ea841509d613a498c889d090a13dc9dd86d7087a32bc98e489d895e12c4009872f113a184a20ac2c90dd210529dfc7f9100a14a29dec4bf1c6706fc71953ad91da23741b983711dcd4d36227867ca5430dc411451ad98ea30a46368c7b189632047308f339ca23b12584cc4d17a22fac5848b969e530dcc1b88aac9a873ab44b9449586ca125220ac2c907aa177c3128cef0f2e1f943ff87f7082a1bbc02e892b16d34d6c15d8835107224c62d888b2925712143268497182d249e0dd91d28c9b320c63a8bb318da31ec9a68be8885b2f944208be6882b0b243128cef0fee1ffc3d0879707aa12bc24e834b0bbe1bbc02e930d081f10e421682f887ab0b242ef892b0f2e1e841ea935b082a103c3749074882b006420a8f33037e004a207c2c90dd20b2413c840f07aa24ac3cb935b0f42177c67785770fca1ffc3fb84a30dda129c26081bb0cfa23cc325d23b26a9129e2539354896f4eb462744a7a67e256a251c6c91066184445942798c9a09e2207c3d512561e5c9ad87a10592177c36c864b082a103c3fa87fd20ea237c37a86f3249223741a784a3096e249c2538f291a85249e242847b06960be41518bbd17de306490592a0896f237c91d84b68947128c826464b8d9224c4419440f87aa24ac3cb82c90db213dc20a86e90dda33bc13c85830ffe4d6c4938b69235a06ec0d984a7081e04fc3258c80a6a3300472b8bcea35b4d6c9a84927a35a4d44493923a9a870dd47468d43001d105600b85b308290f561ea93bb8e720b229d8c6ef00b94e769d8939d12194ede61e862718993f2e46c836706d23b9a1eac2c91f960f529dac7470c253a763138e9ca763395c9d7cbcd1cc22f2a9d4cd6b0fbd4e1e43f901e8c9730045e784510c954d4e1d0839b07d2035a325cc3b18022ecc5ca8bcf01760f841a9864aa69f2b3c68d891f190542060ca819707410f5616486e907a93d0e1f3939a896f24fc25b4e1ba69e2f32261cc77185631346378ec518f912ce93892ee87ab24ac3d087970592177c677827920ea160c2bb87e50ffe1fdc25986ed0bbe121470d83d50986065484084c726a649c41cd809f1e85130e1ea86ef2102130c9a9cbbb1905130e24284c326a63d0e1b393a49c37177c7a1819512b64cfc06d80dd0136075470d533f86c64cfa9bac1fb00dd3d0e4ad849f1e863dbc261935491d72fcc61f805f178112ce37685df20ea23ac2598e33078e1b5c755807726a123ae2ef86ef00ba1b642598e3319024d44719848500ee0c7418b84a51d560be436b844b08f605a405288eb07b20e7a475c91121322b52259c4b311d64dd29bdc3e927354dd67a18f6f11b94d4e1b484c2a6971844009531798c631b43ae89729e530ae400887811e514a8672b90e9084948ee7358b3300d9482e2288bbca3b3029c036509993fe30045d98c6d21322fa2495c2c90dd224aa848d27107394206840934b0cfa3aac0dd80770981420633e91dd0dad3f2e00b84eb08293dbe1b6836f00e111be9af846e9e8738cc755800f082938ce03a81b71d561b5a5b4c4a311d6413446e497398c632046488c7a925f2a544b98c3b1c2a312a495c2c90e720b2423e8625002e105620a86d69253255c60c44ad9d5a243456a8acf1d36346c9ae878b262d11be5478d3d121a37ba20ac18b036e05a2164c2c9095a105423787970f424d6c494851d241a24ac4978d3900e23c7c3fa87e3116620d421c8e6c925f24ac9ad8ccb24da1b4403882bb086210ec41a82f91b2a23243e188b2925724ac498892f106a10e446e492ba4da1b4415d843b106a24b46ca4929895a11bc3cb935b082a0b2449581bf1a7224a43fd8517150d24a649581bf082a12b4237879726b624a416493b316d218440098e331e3d24ae256846f0f2e4d6c3d08415059244f466586cf241601c42d59075200924a62378797082a12b47b78931125e20d421c8d94892b43cc1d0446f882a125448b846d08de10c47e5805c892b24a47a1920d082a424424a8d39095a0b244958515144601c45428a89260620043f7801b04ce46e2495d20d1a721c2c242909316d21b5443f8611254210f4009883915023c7c3ad88d70ef246e44918ae31c42365c8409290925324ac8484495a1221c2c7a18415082e12b4164848509ee0c9424c84af063a12a49ad800d12522da446d81670b56424c2238581089643cc32c80c900ba11b460b8801100e05f424a892115c234f48ec890e892b125463f5091a41a105425682c9227a332c93686d10d9e01bc5118071057610c48498917238a3dbc5429091106a1de48dc826700362004802509180de01c473d90049edf0b242568415199644f424e8aac9e87105425682c908fa335489186cf12522da44988611002603540388a871cf720043f788b296d320dc21e86d492530c94646806e882b10545b4851d05924834256879726b61e8429289291e6639ec25e89571e3f003c5434e7b96d2483425684150f2e))))) (q (q (q (ReplayFast.packedGroup 6 0x50549fe9401081e1e5ca0c84c50a4a019a4cdc0330f75019e9389315283a0d344cd88f311ba50843688067013e4a0a033d4210da21c2c98a863908961ac41ba93d110fe2c5c5ba8c01185232046418c7b17d224742448dd915c22b9469e8a13156a42847c993a70b9e019a4cdc71b0d0e4dba262d3b306921314419883908ee016400a899b00ea22caa10c1891d19507e3cb88dca6df1b449b7867ca7db01d49f6872d0da14ff6a00840f0f2e0b24a0a93fd0fce23bca0d927106c60f942ea83cf0f8e20caa0dca7d11b94ff6a0a9401081e1e843cb82c928322044a0d92f3262a507496093fd11b20db4a0352c187da003c1268b5f067603e4960541da62a1c849f686d0a83749c47a185d527815066a009415081e1ffc2908fc1a4e24d5253ecfc106da0dbc043805f14f94c562d89314a7fb4dd492f82e927f94dd641a916326ea22caa0bc7211f095056a00895aa8271b4436a872f1d55504621281a502a1503e6228a61171d0b7646082dd117550362148427060e0abaa05d20b17dd50264208c12a80f39cc1b783ed15f1501654f89faa8072f646ee8be2a803251460b53ff80ae05749fec06f05894fee9d984c508ee00429fcc92511b94fde4e4820ca7eb0d645f451b586b229b279bd1b51e6e2bd2207d0a9081d4f2e04d8038a5470d645eb51b996962e5271bc7211a85266e0b4925f0c221b4a207d2a1081e1c8425686d10b0215fc4cd440f82f646e420792269b0311dc2d593d1106a0ad49e5447790660c7c41c440f881e11dc38e817b2542360471b88130b02147c9519303801e004498152a38ef222949e88835056a4f2c32c4477a5421b3c23b847ca3734a8438f84ad0d9e1b442c0857f08fa1d640d7847697f72fec4428be7166e2ffa5fdcbfb166e2f8a7f4c00f238a46e40088fe925454fce15a806f27e3091c0fd53ef989a30f45e88d47172d084610881faa7db01cc4598162a7bb01cc45952c786de4b1a986c84f231d38de3f98f1d0ef236048498529095a20cc9168059114a06e420a4d818ef23c74312852d08fa016c41c902f24be48aa6a1c6d30eb206bc0b441e583ca09341e783d707e64d92398c93327ba1b3a207c17b059213dc3988d43261a13dc71b840f25ca4f7c38581b90b0214a440480591b014fae10e839aa7d31c6c33d53e797c2099c5f353e598224f8e6078c1927c3099c60a4e37a61a14b406a847d00b21fcc36786d5205e2d348ee8e370e3a1c6c20a88f316be256a9edc6270bf94c3627b930d1a871b642ef85290fe6350a986d3db0e3e103a398c17b0592204c2c08731261a4a849efc40f25ca4c8432c53dd8c163aaa986c80b09ee1894296847d00b21b3c36a902f0e1636068ee8e8d261a3602398c17b102616049ed92a1081e4b9432c8731078d4f6e31293d988fa4f5e38f86cea7ab114421453d38d02026c77353d18f02497c41a53cf8f020ae441c53cda05e16ac0b18fab8e421b420b1c15902c63eac02e489b913646da9e5c05d058a032403753c18d9e4c8436a4e19a126203c44c8e189f573eac03653bb878e0e828f0cc4d18de37746154eb59d6a47829b3c3d1079e00e412991d2a6bb12245ed494f929e305a990c1b9078d4c3647788dd0f820f5a6c0cc831802318c63a8c8117d2211c59b8d811675079600781e51f460f5a79dc48917d13966601848917d52b7e0a08adf1cb204f270dcc6718f232149ae8c8f1d41358e6018c6f18ee2fac4478c9e99a32f845f28f3b167524be3698759035e4e5a256d0930a52177c3674415801e05a2207c6cf08ee01d475543d5981e3a8460942c98592177c1ea8415261a005c27584ed125e38cc25687a10a2e1fd43f187fd1d0a4c849d8840f12ae12fa0bbcc6b184e2ec46248be7268605dc5c9473b8e7622144418c688e7731ac4478c72881f020c74286d9090a0c5c9e4840f089610c4879846d11ba1b5c47d88e311fa1c2c39d8113027e48844888ad5159e388468d8e1b12423342256c2c90dd212b237bc3fd073912b61ea930d125e38cc27684eb082a0b242ef84f70a5e200440387ef00324c8437b86d9090a3a146b184aca6971c7430944ad9ffa4d7c75684ad08de2a6c9bf4d639d0a252c23684bf279237c473646f7890a1bdc02e815f032e1b5c6b19366a6434f0446f93baa61b10541ea82c90bbe22749a5930d0f2e1e843f187fd20ea49249908b68a6970b242ef8415113a0f5498687970f421ff483a9249264212143f187fd1d0a4d2c7364cd198e230b463f8bed189e31e45db87650a7a22041a88cd0a6970dcc1b893a4a64312bc24e88df0696103c46e530d85924a862ef86e90a59317e7568ad515ae3a6c555878b18be31845a88c5c9be30d94950489d8fea2004294441585921bb420a889d0a3a145c3d083d5125e38cc27684eb0592177c36c84f71be21bbc02e930d26964c8474e53c9863a0c5c17c4e9d987631d463d8c4b1d3a3202990c71b0dae10f4218843b05f2237418b88ed264212fa9a5c4ed0a2e121489c915b27414c369e086d708764c32737cc13108230526f8c89d0f420f5420a84eb0592177c377805d0e721b5c21e843124e5358e254836b1cdd22761ea8415125e0b24374889c925f13b4275883926b6323421e86d7037e4d2a44ec2c90dda2272496c92f18c631d46f88c7a913b0f5420a8e3305924c6444e84ed09d2) (q (ReplayFast.packedGroup 6 0x2bdc34e90df098a4a846a18d63a1264f026a1c00912ae426400488071a86358a87dd3cb1f41350e0048af70d3a437c06584c52542147c84c88f5078e507498a8b3300de3fa257bc00912ae350c00484c501aa201c4008af69c6f2b545678e9b1c42346c6688c9f21f5350e00484c501aa1fbc40388010b0214b402d805908fa4c6431290990592255c9838d43241e07bc1134d438c4a11f4296805b00b24c1c0eb920f044e07ac0f48015107238dc6a188ad0e3a0c9c7f444c5801225242624e7984722e82483ce79187d131626286e9120d2e6e02f8bcd17922e6c5be8bb9047222141ef8e278912389c64f52c195c234f473749078012255c48380090ffa1fd457bd0991ac50f1e9e092e51d5601d41e349078012255c26280090fc61fd43cb909915ee2eec4835229811201d430193969c9748a460949078f424b9481793c12582508432c890707452eee23b8fdf1c952bde00487970f4213145dd8eab00ea18242ff8af7263e1944483839ea63f196488380d3010a1d62960c79725ca23741e388fb0cb12eee47a8e6b16662ab2262c0090ff61f8c3fa87a10f2e426483a8cef098a2eea941cc6f18fa2ed463b8c4d187a4df45f5522992de30425ddc0590ff64ecc67787fd0fc61fd43d0879704f248a45dd87fb276609e43d083fd27820e7a914c05904f21fec3fe87e30fea4c1c9078bbb91ba238c4728bbb10d9483e13c93c10741457e9e0839ca1570d8c1f5939b11ba07bc5695099927a0022207c3a10736100c06b42798daa40bc74640098012103c13c87e5215509e6004840f04f21fdc8554279a802002413c85df0db2103c8558c6d190631ec4428c010f4213dc29187ff18764d5460b9271267e2fa42448c9f15c6296484c83d91c2a0e6c7e58c4aa1571ba46774fc3a81624427dfc369150d3dde07e91d29cdf39bc4864009a152002233ac67511b93dbe68d8f3b99e22fba702cfb71239358e60d8bef1a93017c5de4bb7a6fe388c6b149bd81d23d2244dcc0118ea2ecc6368be9111e3a547118c9e90db301463c8c71176e2fb420a835904721d9444d89bc894f019c641416f879e04a41eb40a58d3e441a004c17b0011019e6008bb302de2f3a004c0a500ce5004207800910da35242534d818c1a0d326a4d3952155129e43684a727662fee38d86ce94fb210445e486d894e29f4436852512b61e843cb8c011906017c5e7922917f62a1c38e83671d564f048d24bfb8a4a48a45fd8cf715ef23641b38af697f749c49cb8e050bfe2d943ac836709a20e6a53ec4a714fa21b63f3886c94fb129c1a485bb0f4213dc2aecb17169e2dd46008c751902320c61d8c7b1d3a2fa4625935506b2122444186e30c4e4d3c64f8ef921422b8c570844b12fa260452c89ff1f5a191c0548f7707b20e8a253c7e50ffe320c098cc011e761932004c0a500ce500420787a10f2e0b2400488f1094e15744088a7d12b60fb445793fb204e04c253ec81111e2256c1f688af27f6409c98f455d8f2e0b242ae810726ae00e22aec8f117f63efc9dc8f6f07ad129e478871b26490026a0080a500ce103c16484a714fa1f9c2ae8009272a196434f936525c9002620782c90f42500403380a5094e29f43f3855d0a4a256c0048c83202e08bc63a8c6d1a924b0a2aec55d115a4ecc1a48059182e36042ed93b316be405c9a58fa294fb019ca00840f05921e5c3d080a5094e29f4292941500124d526fdcbff00be2f326f5c0a100712ae69078bcc947f28fc55c4a7d92b60d242ed80592766204453e8d81a3ba1b5253ec05b11de2fec69993b9068e4bcc53e871d1f1e0f4435784d10eb12fee03d88ef04b201bc1b783d691372a7c6fd40a580ce0292436c7411905192e0de864a8e83300479d93a08c9706d436944159f8630fa15acbfb1239029603a8eab205d019e2078797014a019c3d0864b12b23f7c44d883527a20ad4368873f0cb236048db42b5a7fe21b415a84148c97103c052852500ce1c8436888c702c5029620780670fee1e5c9d98b2c80cf500420787a10f2e019c3f287e71e3a4a0c29280a50c961f9c4ad935511b248a46f5464b9e3a256c46e87c327a24d549148a86814b103c3cb940100ce1f9c78e87e52506149439086d102c61f0c3254067a8024b04033840f0f421e5c9938811098a14947ef895b283a0294368871b11e623743a0871b11e623743858fdf1bd60dd49e8887f180230a46368c8317d2457c6254deb96662a1a052cfdf078e42ac259865911e61a7c46e804b014a0dd40f993d1002221fc18c829707b230046418bcf17d2312c5ca8489193e03a46f58ae28e83027c00786590e824dbaa0dc0cf25013f7e2d88fdea82f0ad49fec33705f14c9ea0a840f0ffe15fc2c0940125821e5ca0b93270e3623cc46e93fd28330da49aa53fda6aa0d9c5435327a62a103c29194010f2e1b449fe932711e6029446e53fd8a424fb42bb85810f421e5c36893250cfa23640508039274f497c9ba52c1a802103c3d087970592129c9d384c5282a14944089315283a4b049fd836d24b6497c0fd53fb807200ec80b53a7a802103c3cb87e711de339ca0d4fdd8b623f727dbcfb718294dbe23b86cd0332017415a833505f13f061b183e70735129ea00840f0f421ffc29084a680cf50042078797282a019c3f287e71e3a4a0c2928fc0a5074ecc81793fa80cf) (ReplayFast.packedGroup 6 0x243cb88ab06e223743d0802b0592465c473891708da509438e871b0e42094c47948e78f2e0dc446e87a111ce1ffc8ec94251f2e40bc7d1925b8e3a2d027d1d25b048e23cc3948fa2a84b1b3c36885d502be01728ecc371056e5074220822f08964762473c371102214844738f970daa057c02e9327856e11042308c1691cf0dc4368815f00ba0adc4738440a32f00243cb88ab06e2237401582c9232e504c0af879706e21e842ea805d056e5074220822f089611b48ecc4611e3b31d463d9327190122ae00486691f2e4d5a395d1d900b900ae00482c900563c7400688ab1c321cac1b882c3002205942244e198fd61fb470c53ff801249b48ecc46d122d1cae45580090e561fcc84993568e5700ac45580090ef20b2440985810e56476446c87c326ae20d42ea847d0d9a0aec02e86590326110a8ecca8706e62372455c02b0ef2002416488ab06e23cfc3e18d94915700ac004800d1e3a0b2445593570baa1b349ff88d908861124174805d08c6064c8db81bd23b14ffe6ca93d786e62a1a9abd123150d22ae004872b99962a1a015d3d700121cac3f584ad212640bc0d487ed22462a1c294805b00565092395d3d700120b24a1392e502ca059c39588ab27fe1fcc9ab84aca85738444418adca853183430887dea6af092c3be83710e3a0044a0a82bd051a4d5a9ffc37125ca057c409851f00ba4e3615b844108da239e230895a915713dc334870b27fd1cae47387310e561cbc9c694290efa00444558f36a85301bc7585427a7ae00240d484f70a5a035423e805b0fe6448c81786cf00561c2c38f93ff284b1c74a11c371282b1df45a0825500214ffe511801b1506434454253d780120b243cb87a10fc24ffc972852502ca059c0af805d282a4f6446e87cb27ae507615b81faa7af4f6403893d6a82b239c38f8730a7ff1f9400487970fc21e849d99123205e1b3c38f93d90e3a4f5a9ecc8d906e24da29ebc8dd0f962d045434e31898638c49f74e5d9082397477c53c786a2472a9cac7e30fde03529bfc27f064d4df61468326a6d301bc038806d27714c7e3b58a490b39483e6238d4717213b86553881c96a70adc02e4af7858611220d4c00905920d940d48af70bbe194c92490f31dc2125257bc00903522bdc1b2869d21be032c5a9932f16b52d4e0d48af70d3a437c06580d3059224f40528009263e460427b9369212612b48178bfb0e161c7490789d916a6254c6a14b53809646041b290f700220af4220844b07320e544a98e6d101a48849af81f5052e2d4c19493490e763b2a9b4c3650a3e2004879805d22fe350a98fc3650f2e1e8429288dd11fa43d28cdc36508be4cc257bc1a915ee1604004865123361cfc25652a1981e211c609519b8f42149424a4dcb976632046148c63189631d45f48b9500821d7c42380e90f16047c4da8a9695ef06a432c80cb001246041648dcb15ee466c3f59093095a40bc543871d119a4da28cdc2c9001206a48c08af70cb2372c065919b2126204c256902f0e3a2a1c1b2877d0426092c5a0519b8cb2372c06580d306ca13dc28f90f300ba110415d82b71506288c334801b0e161c7c8688c8295ef19646e580cb220e466c57b9093101e012c256902f0e3a2a1c1b2821300220af4123833d08820e5414b4af78cb2032c06983650a3e2bda8cdcdcb0196034c1b288090a3e43cc02e844105760adc6a1871f0cd1372e06580d306ca149457bd0f300ba4a8422041a980120d9416481a90bbe189467790f30f421fec2208e490742059c98f46758cea1b3a0d4c00905922bdc0d4852d01aa4c6458e805b1b96200440387ef224646041b2893d165a350c87b8ead115a4d2c7f482bd0882112c22f8c1b03ae1cec6088327045e1edc60c8a9b1a7a4dda6e5c1a901aa372c296805b00b200248c082c915ee448c1b2919b27b24df422f844126fe01bc163537f86ca117c220912303d644fa9bec7eb12b54da61b2877d0022095415e9357a78e0c9a8cdc00905922bdc891919aa64b2d146478df484a700441298b40a62744fc60b4dcb82f6372a8cdd0f7150d372e00482c915ee2cb40d4852d00b2460458e931922460d9427b880b27ae350c87b821326be22b49a58fe9057a091c2208327227e1b3c225832919061c2c39d92571d963052596c1650e421b4a0d4c00905922bdc89183650f0a1e5c3d08b2d0fea1f8c3fd907500b2103c2258dcb224646041b2893d17f64dbc74286d5086e4d5c60d873b1826466c989891f182a06a477c8f8715aa3884136531395c62b847108d3d09862f7c77c8c6aa3372f8c5f38beb04da3e6e7288ef8965b1e843cb800905922bdc891918106ca2cb43f2834900b244fc8c487a11f36256a5a0d36900212cb6004836505922bdc99291230f421fdc8cd879717f62cb4367870b0e3a1c845a08011057a07ec1299312a6af08bc0fd8aaca27f0d9422f84dd227d466e3cb919aa64b00248c082c915ee448c99288111b0e4d5c4ad536fa1ee01c49b2c83308ee22ca9abc00905922bdc9eb53279df22b54710826d18214c963d083650a4243cc24a84411c924c7e3ee92a1856e2a1a57bc3650baa11f487987a10882392424a81670fba0aec15b8b64801300244a48af6a41f192c0864d4380de01c40368fe895ef002457b84c525421a7486f8d430fde358a84cc259079d350e00489530012))) (q (ReplayFast.packedGroup 6 0x507c38e90f30026036c193871b04be0f041e587551542320a01bc2c9006e320c1b28441054605bc75684f7190231d46368c63168a211c4478a8d154a207201bc16f09ee00dc4028c830e3647b20f2c6271bb906a6159937f05f100de0b78019101e08a4289803682fb0acc9c8416f8f42146c01bc71d00ba004c159927280572b8c3b28e211b2d00768178fdf08ee004a00dc02b0012105c0d482c909ee079400e844b0036332c36786d10cd2509466d85910baa3aac21b932f08da0bcc44e807703f212b423e935f0b02201c32c803720fa235c0fa816f18be05f20fcc7970ffa00da00dc02b1292002400e81e51f2e1b5421b843502be40bc891802b03520b2400d932f03f2237c3978011283e39b40fa893b082e094c19c852c84a73ab49af88df089613dc3f48581100e147c32c805d20fa0bbc0b7832702fa21fc9bb8ad51d3638843c5825319a238a45d547e98a520ce602d893f090507e6004802b003a07947cb86d5086a112c00d932f0e1613dc0fc8339067b3ab419e873b123a2b8c5708e9b1a7a4ddc6f743398f2e39b20fcc1e5001206a4015801d1f2e1b540af889d00b6255424140379d0a4c8a00dcf9722462d0c7cb870b0fd2006a00ec1e5005600241648917003a19a4a12837122fd00767cb9123205e00743978b4306e24734008401d9006006c1b8844103f239b200dcf9722461c2c27b86b11506007401b8a8900362a1444188410672350c59f87ef272a33245478a810c722b5c5588f928673448c54287970fc61ff419c48039f2e40bc38587e906e224923f4c7e910061fd4891878315062a1419cca6f09763a148f58a8a83cb00ac00482c91016079466586cf0da249b49ff8cdb02ca10dc179833911be24cc4158e6c8673175444e85b100120ce43c09415274d0ce62ea889d0b6201bc57b88350f2e2d220f2c02b12920794405802b127a0b240048937128626a4891833916931de46a149a992860b240048937005606a42ea86090d9a239c23e909324b216043f786591156064c4d488dc92870b240048937005606a43cb87e30ff63f7c19c93b31156175436684491b2a496415d88fb1352064c15341e5901600ac00487f51002424c0f2480b8056002416488c91016245c4a18ccb0d9e49b40378071057636245a18af7916639ec3f19092928700ac49e8942929f10fc41c494390160b2400488c90056250c4a791230daa350c4708779107210fc46e494f8d9a424c22187ef06e6350a4a1c80b05920024464802b0f2e1f8c7ef8bbb0d9a110c2228373058201b4417c957236d202e1648009119200ac3fa80091002424c891807100de40bc4aa91b683cb1b5421b88c7106d00ae40582c900120794015882f126f43dc3668292905f20bc9ab88e791b61b34747482f86721b349eb8449058220bc54393cd1a71202e0f280090592202c464c3711db1202e01580090592202a108c3390d9a0a4c7ef88ab08920aec160805d03262a1c1088d3891570dcc219889f80de455a232c46526c9202e9ab84658d9a4f5c22143398daa10dc41c429386e22bda108c1bd014d00ae0f2802b00120b2466586cf0da249b49ff85d50b620aec1088293277e0ce42208371150d0ce615d81651996336c179833926ea1e046a1433982ca43ac802429384220794004926d05761b440b286cf0b6200ac164880b052611046c48df111920be2149cccb19b60bcc54387811e7e3ce4008421183ca002493682bb19960b243cb87a10526084422082f906e20d0455642118d9e16c4368816524da0aec41a91631996336c230821115590a4e00481e524da0aec3cb88350f421b3c2d8802b05260be44648319116625141a5429383ca002436785b10da2059493682bb0f2e20d48b187a11996336c230941d155907960f2894f00120a4c7cb902f11560dc4164892503ca0ce49df805b035200241498f970daa057c4ac8482867b319c63c932519090ce647381a900120a4c7cb902f03ca00ac455837105920ce42208ee9157e07e492d433989ee112c4ac8c0f18ea4c946404293801222ac1b882c91f45094e637933518b9079601588e70672002445582c9067a3e5c817889f122e0b24004802b11ce22ac19c833d1f2e40bc36a88ad10160dc421b81e511ae1c7438d801111e6091c9be825283cb002416481a90056239c4558339067a3e5c36a815f101240bc44f846d00ba147c23284370896160c2c088ad10160dc40f2428f84920f3c14781fa83cb005406d870b0e3a1c6c00881e5048e4be41938293268e02148dc489f8e160dc427b9257113e4ddc225892588820af438e8010913f2b545678e9b1a362d24398c73b12390cf61b8938d28490ce645588e700120b24a098165232e0ce44029093194a004444f82bd048e0cf41934339a32e0024455802b03520b2439889372826057c1b88eb1113e0af4220894309060ce419381f527f11cc6004837105921cc4a1288d7056e47c44925197801222ac473802b05921c7c8cb51b9a5f22f3c09c8c3b17d246e462551d998ea32049928c62a32f0dc427b86cf284a164415b8441089611b4230935f1832317e62f937691cf00ac3cb87a11156239c3fc892500120dc446e82c9232e3e5c8178f9706e2476438e8252a3b32fec479519786e23e8e9939424924b00241b888dd124a0dc436794251d560adc03b933891cf) (q (ReplayFast.packedGroup 6 0x6c37682cd127a00da12ed3e5183500de1a5833d0036177c01b852f059a201c466852d0032005c892847d0eaa1b6416484f70dae1bbc8ee816900ea01cc9b2825d1206255c70d83cd176e1cec71b83d486970cf400d85df006e0b34466852d2632449423e90e50eaa1b6416484f70dae1bbc0b2805d263a22b430980130566255c456935f1d5a386c237873b18222a6c55887b7045e0c9c19493c3117a3182166c03700361b6427b82cd12824c5a166c03702f6489a01bc01b0dda00da0b7c8e30d0900de0b7893d0036177c3aa833d0f4200dc26284eb09d2145c0b788cd03521ff400c80170f2e1b6436b818b23ba05a402e807500e64d9412e82cd12ae0d2c17c847b1a02306c2bb8bb682df006c376816e8aff2d6460d416fa80205ba0bbcba7188a311c5ee8239268905be01b84c509d61d5436b80170036062c0b480750a2e13a43cb86d902f64d948d6818b23ba1d2433e4037806e24f4a00803793521e843cb833d0eaa006c2ef82c909ee00dc3fe87fb20ea4ecc00b84e91d0a1b5c0c5816500ba4c7438c86ed0316005c06d88ad00ba020c36c81a925f215fc92c816f0026184c30a87470e9e04e44158177065238c445588c111861cec9c948ab95662ac451d8d3d1cc2479a38cd0f306ca103a2bfc8ad0032097c00b86d901b615fc309801305660c9c1778441069e15dc941457f81061b643a3874f027238c42bbce6f0abb2b5419ace21271506a647191f4806f006c37687550036177c164803700ba057c0cb907108860dc41b986d716ca16cc2d882c100da401201bc9a90f2e1d5400d82c9035215dc2bf8517115622b401b86130d9624ca01bc2c900361e5c4d481a90a2e22ac02b87a10eaa177c72f8c1702de40140b2803700d906a619e801b13521e5c36c84f727664c7474e82c900361d5419e85df27660d244d48797263a22b44998165066a13a436c86b10cc206a219ac4e900ae1574009874d0c2506a64088c1903521cec64141a9915a39bc56b8acf156a346c64181f9182a1c6400982b3066a0c9c0d4822f08963c7238cd05d123e06b42f386130c2a230445d871910e6210453f8b47132526a63fa817a929b2e9411c8bda928708741cf4581892a0d941738580926f1d746cb48aba63a0aec36585b1006e2684455844492671b5c01b89a106e62d92492c7e30fde14ba466c7f5100214ba463c2e9107122765d88c6b17ce08e49964847a4b21112415c90309a9202e18f831b203d04ce09984d490070d8c9a947558e72006a1e5c8f11ce50cf6374801a806f0dc415b84488037006c00b84eb09da00dc1e5833d0d9d0f2e48b86d5205e39b421a9048867b00dc49e833d0796006c27584ed003a00dc40184c309d613dc405882b100e1fbc38593c112ae1d5460d88e50e6242ac3f4482b80e64d6436a480f9d5a4cda405c8030a2e1c6c38587e3120e1cc45718e2112ae4e2a401c51d1005202630888b0900724049ef44c38e3a1c84009433d803613ac817871d002613b400e82c9006e24f438d86d502be0f2c38584f712ae0cf426188070ffa1fc49af8ead120e4e6439844c389d640bc38e8013127a1c6c36a815f0e1613b427b84c30e163a143aa88e111ba0d943f481f918351fa69af8ae31d36303c395c72b16762f2a3aad3e51ff9130e27680190a2e1f8c28d8e85115a241c12f805d03f21cec1598ae315ca0c9c7108ab50652130c60a940911790cf627684e909ee147428a851900ba1d543f88335115a06a4225833c8eab0acc40688e111ba10d46f882f90e5f0c6418a8fd08e572cec7cc8bae8abb1e8428d816fa4b205bc02e43cb92a600da1dbc8d9088100de00d84eb006e1b3a143d049277500de00d84eb002e00dc14386d5205e4dca19fcc3b0c4e312a143c71f050d0ce65ed8ded170d0a1e00d84eb006e13b400e82c9050e05ec38584f70796320a165c8ef20510a1e00c801709d61b545a6805705960614817904909ee1e8428b851d06720a1c3f38bfb26aa339c6408c3b1d3a1b842ae4287915a204438e801312b60cec26a8287064d0ce600c801709d61b545a680570596061481790490e3a004c60b87f90fc20cfc26a88c7064e097c1e083b7283d00de01b82c9003613b4275872b0daa057c19c85130e5e245c21b843508961d548c0801701b640bc38e871b00261c2c4048813049e460446e91390e7e1d143e18327052a46e21e5cc7518c631ec41f83ca8eab245c28c92528e5f253401b472b803613ac36a815f0e5600da19cc51b0e5500de38f801b09d613b400e86d5205e00dc19c4581a1e6110219cc4f702be0ce4385935f19060f2e63a8c6318f6433c59d43398f42146c02e8c172722094e230816e83f3304c7088c1482df0acc9fe4037803613ac276801d205e1b54164803702de233446384eb0daa10dc21a902f09da1c740099275064d05be01b87ed0fd61f84466815f0032005c164816f06ca11040fc805b0a32089c98941f986ca13b427b805d0a5e0b9c159839b002644e424a83d90e5202a40688dca82df1c2c276816f0b7614646419139162e2d3c5ba8bcf190231d46318c2918762ecc5f4820906a21d7c1ed912f26c63474546849108ae116468d897d112624720becf73170505be00c822900ba05f417c403782be0b2427b8037089610d421b91d9119a231c00c801709ee145c28e87f90a36) (ReplayFast.packedGroup 6 0xd6411c80fb172a01041ef89d2997b39ac5454cad81a63342033c2110ff2019a5a4ca1515c6109448f82a31fcd25ce22883530849226e11b908290431c5c49144a79906129c640452d8dd20292253c4a704221fdc3fc803711362c5c5a78b7518da31d46148c01111e1d944b993a11896366454d8a9f1a7a2a9c572891d1ff21c2c20c8c0116ea2d3c58b8911121e1b6441e85cf109a3d743718c3b1a5a197436780cb0a5910662298455083220847ae4973919624ae1f28c1691970d8c4788e730eea1ddc3cc90fb25b100de3ce8036894f08443fc84a68ceb11446ec4233a4b21b22108c21104662bbc43388651196057c4ad9259125a49b436a88290b6216cc4238447197a12641b88f1e8467232c108879f046619d44ad83e51b1d19d611988cb04221e7c3ce879512561ffc4ad836512e621e402c85d90bc6448c33a913e92e7117c1b282eb19361194242849b09320984a0e93a51686004a495c233119624ac40846758caa237433a88f29257361c4ad446f8e76247a119c8cb04221e743ca883d12e611bc3ff892b06d6456c24b8c9b10f201642dd85d90bc6448c5a48b17169e2dd46368c7b1906320463a8bb3179e30ec62586270d9e1c2c86a942b12de3d9c5718ae1065a08cc1ab8e211a7a006c730853f0dc632b264dc461168b0bac220492b915a320c4958b4510f217642f186cf0e1622743988ae31c4231b463a8bb3270a2fa25a2c05b08c20bc417584650882211c1b88165168911be46582110f2a34742378c8310f217642f18c9b0d9d34764658d1d18bf1c2c63d8c8318ea317c7084d1d9196084468e88790bb2178c3674d1d919625cc108879d107a016c02b846105d611945e78be906a234c46368c750eca31ec4408be91902320c5ba8b171e5634e436c8d1d090a4e847f98bfb15c21644553881a9a3b31b43b28c7b110230a442381650d9e164488d881b1a3a2aa46258e211d8934e63b288811cc247ec5928ad515ae2b3c315862d1c422ad468d8bdf0bf6247c2488c969a631ba432e86550d3e00a268ec44111b21a1433d86930ac5329619a8ae288df0bac17b846e92e7232c4ad446f86d6456c23748cb91960842364c36b2551168e69c8cca842342a4108446586e644c2108c5a30ee605ec4b98fdd26ca16cc108935b037e4c0a108cfdd26ca16cc36686c90b560a4c108846492e700240bd85a31ade1dcc3f0897326de32942d585b10586086441a926d00ba22cc9ad907092e70dcc0b3864d19961b5c5b4935b0b5616c402e8973001d329600487e100e201bc4598835057625023f0c5b309ea20cc30793648b7b43dc16181fb0b6220d419188b28b47320c0bd86b10e76168c3f0875b194a1c2c3988ae315c22b947108aa7156a2c5c5a78c6d18f6320463a9241003625bc420808b1036207445d85e90b7a137c2ce81e11e9932961b28ca492d736ac48f47e18b4605ec39d841700121ac43d582210fc21c2c3988ae315c22b947108aa7156a31b45d98c7b190231d400d909710821d94a15881b103a22ec66f85e90b7a137c4b547e18b4600243d5821b044605ec63d8c8118ea21046408b3f150e2eac59f8a8706ca1b643f086cb121a13d456a85311c42006a668d2490cb92cfe1b281670fc2332a2d1c17b0b461ffc59f8c9b11b6329639d8c7b190231d4920864d1996121436c8ef1123d2cfe2d187ff02f62cfc64dc70b0e62317e5718e2118da30a463d8c751d8a1c6c6254bb7925a2eaa59fc5a300122cfc3d58215125a332c5438bab8da21b3c0af85a700b92d9649686ce969b38fc63e4b3f8b46002410f87aa8b4705ec39d892b0b461d6c46d924102ce112422182a3089631ec6408e5d18e919360b38ccb134224b22d1c17b125600242d181650f562afc1ea83710891168e59f800902f62044326822506e22afc22084490312131402e822503d22afc40888ad0b46004426683269693492432e905f0ca9168e00485a28c9b2afc456805b05da0bcc10c8c170c9a211c220816706d62d165438b4304be0c9c0094b43993601c259fc0090f552bde69e8ef895431184774941c8c9b121424b864c9513133c3ac45a38c3a168c49685e487ab2afc1ea822494ff0fec97049a9a76e47824b9c1bb032a029a4a0d26d125b1bac9d848cd892e4b12455c22309291fae478912b0fd514b692087ab0446086c29687dc905716b400947eb91ae0d2c34247e18dae175c87987559c92111c18e82c68e9f0d9446e87478eea1ddc556446f88de1102376c34b11b914b62d38a86898b0bcc241446f890a4e821eac2f308890d2e3ba87770071006e6368dff18e9002601b80090036177c374892480135004004433d8026059436b400980361bb400442c99a7a39bc60c4009806e1d5400d85df0db20b241a5833d001213ac36b818b23ba0f546468e1910fe1f0c374852f19021fcc9aa895b1a66320c63d8c63109e2fa4600890d09124d3a1eac5df21ca13ac36b818b23ba005c0b483d50db21ba427b852f0fd624b219ec33d0696006c2ef80370db213dc23e91250a5e1fac377805d263a25ca1a5c01b0dd200dc3f087e70fca1e5c3aa801b0bbe1b6427b93b30692005c27486d703160d2c8ee816907aa3a74646887f26aa339c6418c3b18962fa46008e151436327a1eac8ed1a610d2e02e86d722724c740b28e9d059b4f143498e88806f)))) (q (q (ReplayFast.packedGroup 6 0x2e0a8f6c60b0b6d479e6238cc717213d0e1108f4282d301d400b85ad02d21b5a8f0c2f3031201726f7c5cb1bdd476698385b6a39b183c30584f500e13a7657788250dde3a725b2d1b316c93a760ac86d29c071d9c28740a18142380c36b85d70da11d062d9913d0e823a728dcc21f1f39457e3b9915ea36b0fe42e84b518eca2d428d9c5b1158146b62d88af2a32f32dc174847ea30706cc0dd813ea3031b443ac91dd03a2113a8bfc3f904260e8a848c3f9212145ee9a191b517cd45a62d592fea2c30d0426a515f906a40f43d551578022004c51151518fee2fba89fc2bb226100763bf85b300393a660b38e9908c944c641a88db089132b602b8caca25723641ce50fb81f600e22b5c0b50ad542a69e0865c803742a400d50eba04a4b9286ac7430b0d433e15d8464a1470c6c0f88262a1070bcc1778296a0bf16ac92a5049819e437a814c86b122d3c4e0af8f131cf5409e41481faa00b45ac924401b82f6006c913478f86fa1e3a7fec69725a23ff428a8fca9ffb4b447cd92dd26613f9e36c8ae50eb22ad430a88ba94f3091c95a46e780aa29e43734fdf858607ea7d2c18d031e0e72768c8d91da23f2a61ecc3904ce30f27d1cc4904ce31327cdc6a3220d3e4e1b8941c9f1b0dc42234f4d863a110a7a2c3531389383e0548e0e876728141d94f3fa5ca1972795caa515193c7e5478d691f1a29b278ec01501ad3bc61fc821d052d3b6647883ed1d9a22bc9fd4ecd86da45ea647cb01191e14ca758c467043a0d941cd4e9d80321dfc94b464d86e61934901800e9d1f39ec2d588389cf70d94904805c9cdf1e041b88f3e9c9b0dcc3264e3791e23e923dcc00f0f7117ae2f587b49c6311547ae4e1b8dc6428a70cd0f306ca376e221844102be376a6f8c3e506c623c42a68549253a22bc9b34ac78efe2b1a6f7c5cf0f1537b69388363092e44042208ddb857601726e5c6eb0bc934762d585e499a311648a84c5f85ce460a5b9c0df0cf92be628588590f152bde5478d3d22d113862fb866309c2150a0d7c1af030a0212578c209225d2a1e06f8120883b2b8420e8af6941b041c2a4803c92574a741e844a780b649fa1b0cbbd231e3062147c0cb0cb9006e854801a84230db48d9417597fe327c5f3413195562b9200dc01b1905019e37186e112f9006e01b813100360d84033836307ce1742033c3610ffe30a40988c6d00ce31ec4428211094e0a3c625853d12562b8c5708da11c4234f45098d970f761da41178175090a0f3406f915892570d843ff8c2918da00dc0338c810422300463d88850262006c5e784a7051e312c29e8265074a2dd45a78b17123e43247fc848d1ed2260c0348a0d13da24ac2288353110a243c5b98ad5065e27cc6d08e2105b233fc1c58e4d02320f8a495c773107a215c42a87ab1966085410f816d24d648aa253c3ed182d0a3e09888f1179e006c3b98211180232040338037051e2b8469e918f26a220f436c87e117763f7c2d593ed27124d6c81388af15f24d9a147c13111e20d8400d8773074a31b40338c7b110a084401b891f123a121460b870b115e1fac2538af1051e4fea3f5c7730b661f8489e87418dae062c577436182620844600806700be2f3c495813100ce0844600805f179e0d8c00d8773006e34e43f08d050446086c9158a870b5601740638cd0803704c4636806718f6221464082110d6231d41b087ff1852317c00d822106c60f9c1cd844b1f363b143f58c4a803730a463a8c6d18f622146008b75169e4b0c56a8acf1c42346c00d8ec50e62247c864853b091a36321b0c067190204c41088c0100be2f3c1b18bb3102231ec63a884118da1d944428c1707ca232c1b08ae11a7a2a9c7308ef910361b64225859122bd0d86625856518f631d44208c6d0eca22145ba8b4f162e1cc448f90c91ff21c5c85689931876294c313841915362ac484b801b117629ec6ed83610dc22c9220ccd3d154e106477c413198da019c63d8885042230046408b75162e00dc5f48489193e2b8c5708ae51c4234f45098ab51dbe04c413287ff185205d411087410ee61eac41e8aef1d2222f40b68619065242844878985182e112c4f683f925de0cbc2e880cd05f60d9c02591608e833004636888517d2327c5708aa71a7a320463a87410eca210440d85911d9a2fea0bacc01190231ec5ba8b1725862f3c9a890a1102a1dcc8c78d8b12e6173c41e8175054620d441c89850b62278c45982fb055d04c65f48c6d00ce31ec44282111802327c5718e211dbe2b9455a8ae11a7a27fc2448c8116ea2d3c58b881102622ecc02f8c170aca08e48308bcf23fe1edc7a287bb01be1d9c1ec83df0a622e5468e8c4b0a8203bc0768a7b12c225741958a51219622f446085cf0c35347601b86971a3a1a0446c8d388ba308843b985d10f5536ae49888349adf03e401c4b6f96de2cf46c64d0586c61eac1cf88d70eea1ddc87d47eb879634143f54d398f3e21948764d1d8ee61eac68e8223043616c49154d31819a0e8a68ec7730fc21eac9b28fcb044616ac97049d38ece1ed23fcc5fb0bee2acc7108dfe8afb1a142be867e8fef463c5de44a786da501c82640679906129c42e87730fee1fe4108803700ce1eac0fe8223043648ac2d585b300ba2ecc6148c01150e0da40ae80c711ba029c4e983c319a30e742398c1693a7037c6368be911e6) (q (ReplayFast.packedGroup 6 0x6ac7ac497592ea2aea59ac21b19d91d0611088b919da219c3a04b2f88ee40f441c4b1b880641da583c1fd1f912bfe70a8c0a9533102c83b4a7392ae30644ab8a73181d2a2e4ff83591d86279c21281a3102e08fc8ff4a739822254c49e917a94cf06c40424a5d87c2297251fc3dd1705288e61e8c3292873d54570493781ae0e741cf930723c124c6179805c81af02740c380d6925f102c48448fd869e234c667839c91f7301c5c180bb1d051e562398195225500de00d8949006d1b9e5e3805f18cd1736914892e806f00dc00d858392ae304201bc01b127a00da2becd49183500de93f8037003624dc4ab8bbd17de1ff402f8c1a8ae328fc2b844f39faa365a25dcdfb18fd12d697f8c66895b2c6c5bc8c7d18ca30ac62686e718fa221464244a798c2221463341778d561d4409d417580ea4f72043d1d5178d02062f1887c806f006c0408087006e232a0b4c777165d021e0ba801b010e020493f8a3d00361004403927f02d2424c25680090d9e146443e865322d505a600d88072552100493f8cad02d205dc6a1878106ce2ccc1098b7b11f61954378924924e243b49f993cf1262465a0bbc28f06d2032c4a1924882d32b1c0b4852a810f05dc040801b24fe2034253857d147a237c59988cb09ee002428f85150b0620f443e82f705ea2b7c71d8abd144612ec539808715161d743c583df01d20d6411c8d171519129e040801b24fe28f493f880d0036129c004851f0a2a21f417b82f51c76350c1b38b3311fa43b2253c8cb003505de040801b07d60d8c0bb80370ffa07bc2539249120219520f7c7990f2a34120bbc36300360fac472808124fe05dc2be88dd14ce21d470b8009195a13cc3c181f503de34042e6939b096a034408644f386c6239446e816909e64afc22e89d894cf0d8c4728b3325062cac40384ad1202196c06593cb007634020bbc177147b21d44d8c00911971ba4436c69d0ca905de1b183eb11ca2ccc9418b2b100e12b46a1828f0196492410e939a810302040bac93d0035051629e862704720eca040c1450102006c49b87fd24fe05dc0b788e30e76255c8fa853102ea304c71f8a9f15ca3cea0bacc7317622f9c985817482ef006c49b87fd028a0fac4654145803624a4040801b126e1ff43fd803724fe1ac40a2886d02ee307c6128765223105de0bb87e192ae2fba383c5ff0ba602220bbc73b0fc226c451e8c4702ee388c3834a3d94ce1faa4d8c8410fd51f865ff8c730eca26c20a2c14502df255c60d414586c6239439d87e1028a2bfc59a8b6b183a2fc460f8c250c4e1d94420841d123e3fe424284190b9a2a6c7d741458fc21cec1f588e5028a05bc5fa8b07167a30bc5d38c470eca1c1c5718ae115ca10747108aa7156a18b43158dff212e2d4442189650a76291c2ce4707923a247c86487f9091a2dba0b7c3eb0a7a05bc5fe933b0eca472c54c84850e0d05be29e816f01be28f4533c7651d8a2a6c54f8d3d154e2b9477c90cd103928f65878b4716e230dc31380310cda298c5338da114ae34f451e8ae3218242844878e31123d05be0b787eb92ae304a0a2c73b06c620f442b884110aa34145fe8b0f168e2dc45d78c37188e086c9d5853d00623e8406f866d14ce29ac6d08a9f15c6425c6cb891f11a21d9c0a28f688fc31cec1f58c4918e64d0c61393291b321d9454c8a9b090a1c1c536416f9a0227641178485263609b2040c01b126e1fec01b927f23b202043b988e324b61fac91d88dd0d324b6c2b1816e8103006c93f8937006e457c3f08867125a44f40408c1b24f20ff469c408180361fec3fe91d922be00dc3f08aef26064c4c4428867125a44f441e877301022fc45ec8e91180e18540e98b6c810322143fd93030ffa02045fa933b173e2f545c0853d0472279473b87ba810322143fd93030ffa32f424483591d22327c04086150c2e2b8c5b681d318162e846048afb16622e0c31383df19a532f65eb8cbd07fa46a61b391a8a6272ffc624934317624ca45f38b93047212241d9530388061aac06681d125e1457e00d91d90ee61ff43fd8083006e236447e88fb0fd6129c69c87ab043648ac2d885ab22be0174039806f1f4a031c0ae910d0222029a3f0c7730f561f84111821b245616c48af8e6b00dd457e459915ea3b31dcc49fc8e51ce515f600d88e30afa201c480925a8afb006c471927f101a1a542be88e91da211742a6854911ba24fc48193030f0247649b65303a7962b4a96ec509185924de96e93028dcf189c284893723c62a6c42988510dcd4c0e494801aa5ff30fc616850926914b7696e88b700352a6647289d901be2a62970c5ab0dd61b3a96ec01b127a006c93f895722f730541338c1a93632ec45f3917b1361455e0079156a58b05b402e4adf81a2100c3528adea553238c345925aa507239494143b393ca03a41ef83b314d535fe284839d073602a40fe8d7ea52f07a401d528387d62ccc1b190ab11ba3e843bf93caa4ff254c00d46e794ae1b9c70a5275802e042a54cca990cda08bc53183cf069e29b2939d35d17e51b9e3738646a4d7238c348925b9ace19ec88d845ca2332e8c6128c1d17e22f6431391191d291b9e0bf86e6a4af0f6c5e7445d8d9e117436b525381d20f7c1d85241843e0be2904ce210f7515ae05e856a8037500400d4fa79f4e312a901c2230f5547c66048bbd1c56) (ReplayFast.packedGroup 6 0x47fa16bca1900fe1c2c4a98e0515c63684710856f11ca0fac55b82d7180e079460542d7985e30e416b8c1c8adf01fc3858a19181215bc6054b498ffa22e22b7c6270add2ade3538ac294cb30444a4895327c6286251dd3e1181d286603f871f1835282e1ac8f5293df08843ff87a916de48f428b8fbe93c308845b7894385420a7418a826291fb2e849c28bd691ab295c69e88fd14d915be5aa8ae32546279a0f0c1e123fd00be358802f0e16058c61d8c4b162e2dd46368c010c4e1c8438e871f2712320c2b789511902256463d88851516017c48e8be916be2b8c06f8a648adf305c0b1c02f02c61f844ab856e8e831d744678c4318c2399c610456f92923044385871f1812233c3ad871d06ee1d743b2856f0e82306c702805f181e2b8c3fe8da111aa31340f28c2a91ab38145708d3d06ee1fdc41e87a527664d946398c471cce30923a0cc0f0fea1d0460948899a1a07922b7c70b0e3e0ddc23d88d10eb61c7435389531836381402f8ae315c2201c4f98d3d0e8a1ce43a1856f18320ddc22887f7107a1e943d3852113c2145c0fe821f042a16341c5805d004e02a40ae81988adf1d74607416382c61f8216bc8851b2d058e017871f0e16255c6048c0b0c4e254c0b141ab9b522cda01bc00f002600da0b1cc1b1286381201fc00f00260044540403780222ada017c07f006e31b4444802f12b231ec60086b10eba318c3b289511902114463a87690ece1d6c1a98c4b1876189c5a78b75162e0ddc4a28c8326aa22140008a8b17d2058c08a803f107a463c56a8acf13e6346c7fc90c9123e12347b4898d12c2282c05a83e3070d00fe22882d7022a1ac43138b75162e2a2c5f483ed110a0d4c5a788d5185200c401f8ad51692243c6688d7510aa3d7201fc53d147638840d587bb03fa08bc3d6829d09ee00fc2b748d5a27a07541f686a9008e1d6478a8dc70c4203f49e591d327a20db469442d78c4e1b64377892d12222bbc10f8ad50f5a296466b416386ee4d546008c4b172a2cf497086d9227a4c54368900d16be22cc9c4816302b22bba017c88912a201fc7f48c63111230041a98c4b1876189c6368c8108a2271446a89e7159e27bc50c82d720821dcc4a28c83121e20f401750498682087c5ac504186ee4b0a16bc959111100be5718c0108a20d4c5a78b75162e0ddc358890f26a233447fc8b490dc23d747b4848d05c20b5c4dc802e9fd3222403f89510f0a25647eac945244d1076420841c9fa74284865479791ca42aa0f7c79703dd3f061b98fc0996b0dc465a4e558c5249da6fbc3571ca9345e5fa8df69a0b0dbc68b446988d23412789cf1300b919360b3864c944f00d45134ec7a11e3b1a7e4c715222515062a08fd283df1dc40f742cd8aae0b327e0c8db27b11d561b2875495430dc45504fbb836a4de27d7c0131fd13d66478928c9eab06549444effa0ee4bc2778c82923d132d61618cb480030ddc000423b8ed208ea74ec7211d39160602d8580878f194c1e34b4186e22d02741c76525cd1a0e1f486829cef006491b4e5786a6465272ac62d1dfd38ee34f90489c630d047784e1791de4262700c35327a937ee34393e896f70d9c5bd4df785ee49ba64ec8ed1939369e46b92ea80d71a4c0354d9991e24aba694c777242d345e47892189a1723b46854d0586c64402669c2591f75333e1f28e008ce718343394c8991de322265ec8e524c930f603b921c986716fc6944bff8ca643e25fec43528412fe6275905897eb0bdc85c4b59880a46f2444c07f182d08ee444823b0f6d2246448823f268929ce047940c80ff252403f4a0da81e2f8a376c6070b190ee647286950cfe283433d437591c6369a03fc03714e601fc4718691127a255c484867f12a60f6406f837507d60ee43b9926b1da223721dccc1b0e762fbc6788ae313fe3d245eb437580fe238c53980370d22242433f83750772041c376437580fe238c348867f01be29cc01b890912ae24f48fa8b590ee649ac46e80a306ea07b43d487a70aea219c496918096b30f645f78c1b16b22f5c5fc8e251e912e9626682a0970f2dbc11082a1053a0cec131407f92ae01fa1d9cbf3186a30bc61f8b8717b649cc60e8ba5129a03a429e91ff07662804467940491fb395447e4bf184423f025eac6331bed2de63b98e7296df086c8784b3d9cae35ec6f14a8b910a122448f8ae1142634f457184511bb21b8c3708a8a80ff01fc60c4741967a2dba03fc03700fe1d0447283eb06c62e0448489370e921b423a0cbef006e29cc03f893d12a6304460a8c0915f62d9c5988c0b17ae306c7db862706b2327c5718ae115ca27fc71089e7217e2ad43ad87670ed2304c3a08ba1047247fc3dd80ef01da14f42a08a7b12c236c41958a510dc2186c46047418ee610043a0923d0d4e23646ae4145982230246058bd71706301c0a28ba080ff2fbc49e803716f2302c4728953182230546048bbd18363edc313835300be0fd448486a70e92301c29e91cb09e6304c3ad807e97032394355914e96f3254c49e8bef0d62482c6088c1518122bec5b38c0b17ae2ef460d8fb70c4e2d646788dd915c62b8437186e11a7a284c545cd75231e25f44db89dd15152dbe3b9885d16d71e943d393b320811d063b98740967b1dcc42e87a50f4e4ecc10f8215245506ae29e862713e636844f3838b03ca19b43b38769016a))) (q (q (ReplayFast.packedGroup 6 0x1c74595894921f23a1447387812246350a333c0850e16227c33388e511b2235c4a480850e421c2c2518bbb27661b3438f84bf26b63d3441e844b1836241e7028ae315c2368469e890f1351199e042870b0cce227a47ac7731d09227e4838ca520d1199e6ca903717760dcc815408592ae02122dec04b054115de0a287a50bb20172204c40903aa1aac09d44b5a5da206a256ca1918890cd65c78b9304ce2e3206ed13d19961dcc9b790ab0da502164a486b101ba021447283350ade071c25a88d911ae12b4375892d057615dc74b84bf16d2199c7788af28aef236446b8ddb218e2fd43658838895b332c367931524da227c0088cb521c20bcc2de4335810a239446c88d701ba25242568335002e059c7268ccb0dae12fc37580770b6d0cd64a480dd010a235c46c88e5095a15dc3678a8111ea0cd46388c4f082a30b463f8c7917da2a145e948f58032235c10d88f519d90cd62c88c190e76304460a8c130eca210440d833515512a064a4808511ca037446b88d9095a15dc5408aac8aef1b642bb4a858a7a4f1a541c2230e3115de2bb8c189503235c3348bab11ea0512256c4ad097e4d6c537c867128112b62518e4d1bb638642568aad0526057c57784c520e912b62d9913d125a2fd498e408592921ac4042856f038e12b425ac55d096912b6358856f038e40dc44f84ad199528ee5678d1b1f6e247a44fcd430efe16cc89e86eb0a5e2bcc56391cd0a55157651d8c10810b021436c855d1292306c60c8c110e964cac605474b982230546098b0f1cc10216665855d234e0214742834b0eea12145418a8114de2af49cf8a84810b15748d386690da2057c3678ccb01ba044c55687750b5a169c5d588dd011205141b287fd16da3bac04180850d56240c09e434ba34e0dac742877506964b2a2aec7730aba1bbc4968aef263a0aec5b491a70b621b2c2d991311c9a01bc459471f8ee60a4c70c89a1089220a465d455da27a332c3b993150da249b48d38d95087e219c44f40dd92921ac40b280dd11ae236436886d70db21bac49690c7276623d40a2856f038e199c9af855d1219199e5b482bb17ea111a0a2c7a905ea1e9206ec94902ca1ac40a2856f038e037458f855d1ab22432326c1651f5503760a2807500e625245bc86671a261bac377892d206e0aec6a184650c9a43cc06e4667929246e435881450ade071c3558667095b1b642564667836601d466a86670eb112b62b78c0b180e30548c28c0e83972fb438f8be2838f12b46374145a452072c0e38e5f0e9612140a2816500ea1ff468986eb125a087c719474b82ca393408781c10e961b4272fd2290396128c5bc83491cbe49948dc523786e636528dccb7902ca3934149806c9cbf2de43b987fd19da46e410a892d199601b25bcc07300ea2de20e3d2290396071c72f923724cb12140a25237a45244fe0b28e4d021e07043a886d09cbf059403a87fd1a261d44375892d1cbe087c08781c11c671b5c71985b70eea1ea20e3c07500e622cc0b284a3246e071c0d98aef227e01720e5c0750d56072c91b925b010649948c181bb080604e47aa80db24d7332c3758e5ea4cb072c0b28e4d0e8e1aac92d80830da21b5c46e91a70dde4ecc1b280db1ef6240c0a0525b88163cd291bc07500e622cc0b28773094602243ac86ef125a2bbc15d8b69226148a60b2836b095626844968faa9ce71dd473951f997922f4c5e891f9178d48761ee8f2096e3016402b887c968f0c8c41d4b0f9ca237fa4c5cb0f168e2dc44c552198bc621e290bc03d00721a12905d243088147d624c82c108892c86471810107ee42e459051eb849a0a7a8f4ce7917ad469e3bb91a69e9b3d342234ee78cfe19ec07d85490696469c77351198e164462820d041106d46f608491d29daf3b9c0858ed691f723ec607503786e240da880c67b0cfe44042a691bc86eb100c1ba51e19e922fba8ecd14f15c5475620583749dab0fd476a51bd889e2e7636b8b9d0da12a1e5438684a32f162c27691c0a32b4c6c6ff518186a22df28bdc19301b9457e1a88bbca29f27cc8f8511997ae444e6088ba123d6304a880c67b0cfe13bc22786d6a1f312a42558faea1e319ec88d86cea19b391470250cb85ee120a66ec2f719b936d60808db4a183178429750b99ad60f4a5ddc773177642ac36a506fa0de2442855c15f15dd41de2049076a13308845ab50599826398456a8e2111f90d761ae89649d33059c74c90410dad15be2b78c34a08316ac8794cdd90fa020466e4b3f80b2015c43c439586ca2cfc0b38ed30eaa0e540535013a1e601740af87549ff3100c7df44a38ee621942d5847726ca2eec2518ea30dae059c9b74fe98ffa100491e4fbf86ca43cc87a839d0446033402e4fa390ca39ea7a9d3bd0f59335e3d580090f4d274e4d082c68a7f14fc4e94c4782be112260ec6ad125f201c4974b798b660cf2532c5b31075288e490891d090a21fc7374a199f46310a38fd3e717d515be5118c3e85af255c5f78bbd14ca2524608807f0e16286416b876512a638145718da10ade23941f58ab70e3e301c0f28b79188d1c7e47283eb156e233c6178c391cce30722b7c2d712a601fc50c8c0918161c7c60c857f0e1638145708a131a7a2b8c6d089ff11a2404c3b4876715f62cc45b38bd7182a15bc076895d12ca3f4c37086e3130115be46786710f66) (ReplayFast.packedGroup 6 0x25240d485310d2243c488d86d90dde24b406a8c190e96306a01fc16312ae254c49980dd086e075c01f80851292097c59f81af21e621e454182eb08c906be04280dd035e10dc0eb803f04be306c37585d922321b3a12fc7fb06ca097c46b87770e8e2c6c55b8167072a119c1118f4d1ea500fe4a4840f069611ac879887d00ae433c01f446b8dd616ac59691231d2e12fc675831d1a861dfc41d434b881e0d941a587810efe350c0b38e990e3a1c847d78e97063a41047a6440f8ee6128c1a58867125a39ec1608829165a12fa0ebc1af01ba075c207846b04b9075e21b81af01ba021435387fb1292168c456863f11ae097c3a786230a42163c02481d718351d3e1b290f3168a21e212fc7a70f4a086c11185212025075e31f88d70ff61a9c7fc840300b2016c37586230a422dbc0eb85770f4a161412f86cf107a37e438584c3064e0a8c39d891d15c22a9c6088c130e831d9440e463f86ca2c6c55b874f002a059c4d083948b47128c70c4437835e037404286a7129223941f59229158610dc24284a921f21c743109283115a4d7c3a08c1918360fac1b2846f15c234f49bb890d08961b641cd839d0b461d6494b863f024a340221bc8e5010a1a9c1f58909158625241b283cf07a2103c87984670dd6188c8b39137073e03e40928b6d0e3a3ebc9b384370a26169c43a8dca86974d6c5b484bf125a1c8493641af81ba02147f68c1b0d4e0d946ae88d71fd2157206ec93301ba0d2c24280850d4e1fec4a481af1832306c4158a3b08de1b645708c150c9a34f425f8077063a5024487844b08ca1d1c55e801926d6157c540821902be017431185210b0920ae3b9848510560c9418e935b107620f457785b302be2864540482b8ee620aa50cc44b1431071e11c8f20835f252404287fb01ba0d2c24281af1832071c60d8a3b0db2193425f8111063a2d2c1b9816708ca45ec0534a3ba58211ba0e3c34b090a03744a48085035e30643b98a3b064a0c749ad883b107a219c57785b3125a057c368870b1502112c38f81c695033d34232837100dd28ee3b9834b01ba20ae25f872114de20aa50cca3b121d20ae5b4892d0c9906be35380470816460c25f8077105503764a4825d010a28644a486a70f7201241a584a90956239424287fb01ba2a0460d804908de2b8469e8b57121a1b648db871d0c4216343ac8607035e1b4a5abcae314b22ae48db86210b1e13dc5ab884118724d046244b57a41e30da540cc6f190a31dc8e286210b1a14c48ca40dd86d61dcc595903f1502219c49691b70e3a16c406e4a818ee61e9c9b78abf1b55286604291af126526a69f08c1086970d2c499c94904b920ae3538807008e102c882875722191d06310854710564d2a21bc36b11ca0b04595844902ce40dc037434b810a1a9c3fd8949086e2a04024834b00ee44143a68743199624ca1a5ca81086e252404287fb13520d2c1308a19236e1c747268740869748a41a58e4d0e3a003a1a5c8e506952a0621b80850ff61a9c3dc8a8100e604445a5837302ce029c8bd8f4c96972d2c3ba877700dd2d2e0398077169601bc123821516812d2e28b8145125a2eac3858c1b16873814587cae31b4205f66048c0b02fa2f5a540c0850d4e1ee421b89490ff626a450c91b70e3a39345a18a81161e085459f8a850f523ba42908f9300b92d0e3ba877700e12c3e75b8a80950b2cfc8654a819686145c0384a198e4244fa4d4c89f236e1c744d4489f8e4246e23dcc8e51da910de4a480850ff61ee444f8a1900ee2a04499801706e6059c7a689a10892120c02c892d0b6e10da499c747157a0dc415e8441089224cc0af90cb0f4d2a0603b877305822a041918a85157a276e1b989da950b2a144644abd9ef6145c0374a8185821dcc437837315012a161b8893316812a0616087731cde20ec7bd84eb00dd28668d782610ff6252444f91b70e3a39343a089a98b62037437780d512591d063a38a1915021d0428b85210f4626a403847418f523dec55f874095031e943d38517157e3ca42204a1994321ea43d28b3f0989286628b85211e5201c449987a713533e4c43c4933957e311c2624907910a3c8244fc72102ca46e4726864d0e8e24b449981448f7346bc3fd86a7008e102c3dc8073221a1d147268113268d1ee61168263042a3ba482b82a0810b254c0424437886e1b523a0c3710881103e1b28e490882057c0b38c5f081d1c7e77189208e33236446b82c110dd199e1eb900d089100fe17a8718806f2d743dc9157252200fc01b8b610c4e297219ac0e917050b5e0398077063e458c22484410536057c262429180323dea0e3cc3f189e2fb45e98b4b17310216042816382c60b5a043c841285502164ab80870e72021206ac77305762bbc41c4087810a1c2c44f871f0cce0214390871d0e161ac44a48faf0ade072c16081c70e823814256808715c6189c1b28da114c20cd420180d511ae0a448798e7b21ea0bd486b429186ca016c2d58e8f107620f474b8eed120d0356042870b0cce1c7c4a486b10ade071c3a08087095a189c0e58e0515c63684530833508061aac1b28721165603543a1874512124434406829116ae43d42258d1d107a241a3a0cc71189e10546168c7f18ce377488e8e86810f072c2b78e05095a2b8c3138e9b010e0d444f3874118211c7e042870b113e0dac4728667010a)) (q (ReplayFast.packedGroup 6 0x1f6c29384ef079a1e4422e43bb80fe0eec00447c19d762b4a3c8c73f12111cae452883a8453100c5644037927a009e03f803704521dec3be8779004e05940df8790807b1dc447085510d2a465c3408909025e0122013c95312ae00dc38e807f004e1fbc11488db007a059c0078f4d006e01fc11487710ef21c2c225894926be1caa01ec77d0ef62ab2013c07f04521de43be877b006e1c6c38e80270ab600f46b58a3b0fb100f601e924b0fb201bc18d89da807b202418f89db00dd009e03f88e1006e08a43a187390e3a1dc43bc877d0ef6236c35389091292009c3e7803d2496059c8918f4d1f2e16dc2c78ae71659009e2c68585004e11f4891479180e601b41b982d68e8f391448e46cd8bbe14ba114c95712a608a2207c60d0c221f52114c94904510eee2f08924845301fc2d1807f04521f8c1dd8037081e1d1c00688a5058220ec36685b319ba2a023a3c721236d103e01b807f04521fbc3f187f10c7e1c2c6078c091836103c0fc472b98321cac487446586360c7c7e842d793a61122114c07f0c7e0eec01b88e10e420d2c54182d70e8e11ac11489db007a2374274834f1ef61ea40fe84648e9f1aac92d44658e161cfc79a925b07b211923a3c8a5058220ec4ed85b300790b5e39084c3001e20aa114c07f11c20eec01b872115060d2c31f93b908d6276c01e84e90a9613bc39782d7045221d49af80370e161cac60c890d26ee1b6422586d505f2057c02e87430bc91cbe18c83150fad1cae56a8acf1d36346c0fc8c3f18fe31e46338ddf185911ae18d831f0fad0b5e01b887500fe1c8447083bb27722a0c1a5863f049e265418c831f13b600f4274854b09de0b5c1a787390daa057c21a870b00fe238439f87431212372c1ec840b00ba0be40fe8465983647640fc42d7863e482c16b43bb806e01fc47080772852183430887d50fe223747428d2e806f254c4ab807f006e1de43be877b077649ac55643bb929201fc01b87790ee21df43bd807500ee01c40b38e4d19961b5c24284bf0c16181c1dd87f10fde1f049178464877723843ec83bb0e92242201bc953006d119660d8c091f62306c48f8c0f081f1fa4204c509180d0e566079185180d05de6308b931762297461340378e8e00da0b1c559035100de4ab807f006e0e544a488e102ee1f8c43a80090e96058a19ccc19121a2b3c68d891f183505de4a4807f006e18fc03b807511c206bc0eb86cf0dae1bac49681671dd601c4204855509ea1f5430281771d0a096a0bbc8e109ee1b641178251022623740bb834f18320a14025852f043e1e9c41e82f1121a0a8456a83d914b227fc57f8339185d0a16353858d050a24221bece9b0f220df44f343958b62228c5b2403792a600da129c2bb10c220d2042cfb1183500de0428371006e01fc7368252867b44bc232425380322e740b28011057a0dc431f894911c22a0c220895700322cb42db86cf0dae1bbc0b2846a810b252401b807f067a1f8c43a87f111c218fc935822926d202145db805b04a611849dc816504660e52204d2a5035102164a4807f11c200dc9359369067a1fc43f1863f045221d49af87ef081e39b41b58c19072a059421f93b90e5e1b6449682f9065230544868ad7156a2b5474d88bd010a1cac6048509081230b2397cbab0d9e0be4277872e872b238493593690fe21f8c31f8229129221d436b86d109de24b41ca82b327921112207c94900fe18fc01b87e326be1fbc3f8844b1cda10d466d86d70db2164460c891115aa2b5c74d8aab081e303c6718c12867b00dc4a4807f11c20c8c31f926b254a00f43a784e909de152c377892d067a1b5c06d8073150625040a28957129221d49af807f11c21f5c18c892d05661b6431f889f08820be41a7836b03fa08a497c817700960a7c1ec8c19121a453c56a4177881605da44fc07f11c201cc44f42d786320b5c14c840b0095250615980730c7e238418a824f1ef621d411482f9113f2ff446e440f810a1cac6048509185a309c204c883184902167d98c66806f00dc04283711cd9021601b82c306e2252403f88e11282015c04284851506126c0b286d1168a111a042d1b9081e0bd4a11403780fe227c3f787e30fe225244708085128218fc02b8b4b16c2036c5ab8b5d114a1f1494c81a9081200da5b0cccb219e003c5fa800c96bb2d5c45291b696af2bd42d98af296972de403683731cd9227e4a4807f11c202144a08b57113e126c5a54b5795063934207882b10ce16cc00988a515e52d2e4a4894100ae0aec5bc889f00da483424290cf168b1b642258cb710fe30648b68c1a965b01647974abd8aaa13d2541c34b1ad6149c3eb4a3b864a22c241fc883107e1d7c098c81b0262247a50cc509183d20ae01d803d0fb51d3e36786d102ca0d2c277803c8e97155464c474786e24cbc03f463f86ca33922d1c371265d128e0098011242d11ae262942288cb3ee4612440f9c9a46e40068013002200f420743238fb61f5419188b0886f23843f8824f0fb5103e9588f368773152c73b4395916237a21a5c7db22c61f5206ec7f111c2156c02180dc84bf006489e866883af182c30387d4835f1f5c30787da82c73f0446e40dd8ab600ec3ed407f927a01fa042c05b0dd649b203fc95712a600fc38d807f1292097438d81a90d22238c8d380851dce15241dc9101246e00f2042c8e30e36) (ReplayFast.packedGroup 6 0x3de4a8812504c603e407f80fb01ee134c403801b0d5216e40b58101080a011c23a847d06760c8414b8e310426017401c85130b5215241e484f488fb474c260854d08be0d9422382bb0586017401c85131e4d11d625291d30a9a157a131c1250d52134c07b80f90ffe3ff407f80fb100a1014023887504c600e423a821326322c7423e8a7923a6157c45687230c25157e39988e884c71aa42dc80f902023ff407b84d3100e006c3ff8047003215241e4855f0b0e144c938805d043a38c49e482628b7310140668579839e3c522afd31909ea174c2ff85b8879303e42a480ff02021aa402388d711b613b472685870c0635ac718862314fd049607c80ff01f61aa42028047079211d42a485870c460492136cc7b18da09b463a41258d5210140928f15039e40aa092c405019a049485944759f9600e41098a7923a615342c3861d24e20e6a1e4c0f901fe040407d80f70d52101402383c9024a073c23a91d32056144c01c821314f111d603b84750032144c1318e3100b911d67e59244879303e47fe84d30ffe2c7407f86a9080a011c78a80cd2166144c9e5821314f2474c391862481f3011c20286a909a615e407c83630e022d6406681250792201c40287ff01ee3f521e4c4750abe200c9e5821d051a017426a851307924a742a38f2696b31aa420281d51e291c0635480d10cb642442ef8f9a8af31aa42bc917701a2072432d8f9b0226177c84645798d521014023857903aa44322bcc4d3100e1ffc40280f70d52101402381bb03923c5406690b300b62d642bc8b870e023f525c3c1bd0eb12d660dd90b316b24f2c28986230b0d2d660dd90b3037a1ffc00c8624960318a43138c408c4b188c2c386250eb1157e109836708ea4c22269c0f70d52101402384d300ea03fc07e81c9170e45dc2af80192385157e354840509a6072478a80cd01fe03dc07e804700ea44144a1821d0c460172269c0f70d52101402390751e2a41042af91d30a9a151c802801501f2098c269829e8abf1aa48208b0101ee1014023833b16b20a7c109824d0abe03ec2a48679242d41d607b86a9080a011c06880c3019a049486293cb20ea162c2a3854923a6044c19d91eaa18b00641098b6f1b720044802854d238141d69e5851324e201741a0907481ef1aa420280470fe64b7c85580f723a6153c820858d0b16034406193cb0c0a145c8cb8d731ae2044a07bc7f3080a011c96f86a901ee06ec0e4806d1e2a152c066858d0b16176c859d27122c20172855c24f06760a7a2c4c61d0b1142361b49090a0eb412c14f84d5078a098a825c07700e60cec14f8d6b09a9410620280471e2a16342c581cf0bb640ae93892d300b9157e131807700e6157a627c4ad189d401601c81130426092414e4b01880a2c043548f1496031014267912a8abf157c00b811286f72a3c8978203160234f43af8ea11bea37bc1bd845914da26047c189f09fdb1dc43f287a49fa71fec35092388323034c20186a5032205027e0c0fb250a4a9480f400f8cfe03fc0074fb39f6638d403f4fb3880e306a7d7c365073a43d406982f500b93d4e47087710fc606bc7194f3783e6236446d81af0fae22944128f2fa05e0042796cc011cae2f3a0cfc7711e1d06760cf819d075d3ca661f92dd18cd3c2673b8c3a9de324f4a0044a397ae303c5c1835909453bb611187a69dd31f9c45c4ee785461d0276ac9e305593afe30d88ba9d030cac4c44d598bf63afc45d4d2b90aa34aa50bc77125b5156e277855a8947302c6098cc70ebe285a007c00f09452f562d888d7236620ec6ac80150589019e85080671fa5121e1ac8edf0a7e2f54740895d047e121c07683b483e307c412d4ebb96b207a41314eb7930225f44b28e8101da0c32214c15108513a663be8ad285cf0b9c1634e8784a23d6a422c845065a22f2740c98912ba03b480d4e7b8efa092c0d74e5f9cbe304a73bcc290a12318a726c0171c99397e6038ddf181d39362a48f089c8b3aac2bb4e338ee249726fcc7e30ee20d2a6edc7790fe22502303c6070dad372e607884f183136ae20884d49ab301d42d891de9a87395c5f74d2f8ffe498a5cec21f0531181e30384ef173934762028f2c9a27086c8624ceb855a207a670c81b19c24dda671c771231133761948a7c99b7152c27a4cd58ef61df40374cbb97962f3477c8bd08caf1a8c32b4a8784463e7225ac7651102210425a8ec48ad314c42b48a8686870d0c10e82a081eb1fdc07a8cfe996b1ddc10c87a699330ffc91e4c878ee2075c75587a5167e15da630c77b0efa01b2623c79d001130de3bd874b00252ff6230833709a92eee3b8851d234e23741b9882a975707247404b99849e3d6a5bcd25908812ab65568c1888bb11742db8b9d00b247725b4c365092a119c173844696cb13bc5934b6186da4cba5aec6a524b52d5e054908c822f2a3c69e81170db23a825a5c77324452d16062865a95ff1a9488380d1080640143528403190e00244844ac98d423572556cbef1cae2ef2551d093106e2976849879b1075276e6088b831816301c5d089db17ad27ee4ed853d119e27924edc53d04720f7c0748aa313f5274e1b48ce49283229485949258ab60d2a44fc8e1209508966768f7b044a016c1a4486184a20fd42fc8e2c850b23840d7854f0c420a123f4c1d709de0d2a3e7c8e10fe209441fa89951056)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x349c43a8345038a17642f18cdb0cba03441c885bc838b254403884791a4e21d443d88d906d20d9c46d882b07f240ac02e80d10686012c2a58db280e301c44a887f30fce178429487ed10ea426c58281c50f8e03440258e3080e31f9c3f987ed06d20d9c46c88db0c9e016c2ec85e30cba03441c8804b12a221d43e68125247601be038806f22611f363f387ed10ea0fe43e687c5052e0cec84f464f8fce1fb4327893992a221d2327d2710fe21fcc1b4836306ca0d9c46c83f9107a071406980d110d6017402583411c62093c3e6803b158e04942d791310c9e251432a868706c60d9444ccc83172a315c5f48c0118961c343178ee5166d193e36c864f039a251426a81bf0cf6320462b8be91802312c64181ab921a1c340d54479838a0e441b388d901a621ac06880cb0ef20fe441584c908f201741a082a10096152c66d88250fa913262f0851500ba012c6dd447991b21de44a0805b0bb2427c27a8cdb0fa6012c14e41c58ef2132443488d91282071491f847890d30fe41ce909117ea471a23cc3f922d612cc848887d1132427a0e2c4c907f245ac3bc886310d611e443487031b860e8c895917f1f5e0da467c903d0cba14542748a5d0fb6228c13d9163038a06640db84d489930fe48b591cd0992477c49c886b08f221a43818ccf074606647d7828d09aa06dc26051cd8fce1fb41fc916b114a093c8e9916b0ef211e4434870322561f7c872865c89931fb43f391cd07f244c445191df10d611e42648dc3030a45fc724836919f216bc0ff51df8fce1fb41fc916b23a702048e3887ca39b0fe48b581c510d640ac04091c78bc219728e2c0d30cb942a60ea86a91a39413661d86db18ad3c4683c868490433da44108c929c5732043a38c829b930b941a34d359a6a3d226d1c1e904b536063148b249a1f3f946868cfa9a0b1c346d18fe4993330646048c410c52439c8934bb7944a2b3a5adc3ff008e1ffc1108c9916de27846e488d906d2145c4154b5991da3a1c68282511912149c0dd83d30aae4b1a07acffd11ca1ff46448e870ee22184298887f06de0db482692a509d213bc605814501ea3034831870d1e2103d6496937080874924854402991b21ff479a8401177a0f647fe8bd724b60d3c46d893d129200a460d8c19176e302c0218bef0afe03d47e24043929230645de893d17060d3c46d837306e2010c5ad8c0d16b213a460487a50f5220f40fe91271a1e38aa5dbc8d91e6a10043fe893d1836252460c8ffd0052496c5c183d917ae30540748bb706e60dc48e28b5b1f6e411c274827d1b912ede5de88db17de47844fe80f59a7a35a407a402991b23cd42008bbd127a306c5eb925b17060f640148bb71f6e302c07491c51b0247828e2cc1b00863db46064bb791b206a434087270ac52d6628e92bc80870dc41b98b5b004e1ba47f5402997ae24641bb88d911b638d43f8804308161f6c3ea8b83045e21fc8e2917516b227fc1b98ae316b6247438593c51816418c6068027176e437c02b8028a38b037c98080e918150c3e48e830f1241470e0a6940ca3831ffc6be51b98c5e13ca8dbcbed20c62f7257ac70d15262bd28d8c7fb223a148c573858f0e9a41128cbc5e10ca9462603b84bea2f70fac1ce51778f46197a8b3c6550cb217843ee5165982a384448e8c130ef23eda8abcbe51bbe2f828a7c69f0ca944fe07189609b0b361444b85f70f7544c6417938893ef26444fb4ea59d4a1eea7b6ccfb0e1a3db2891c62f0e1a399a4fdc23907b60d4407489fb140645d288ecfd31589446606781d102711bf634d86fd1fe144064339206a1f3196c2ef8eb2a1af1a3c2a8867c8e13065c38450cf8d3e3faa50fc6fb143d431e1b1923ca18b23b433c81bd069542e62258f30900b0d8c1b38563254a2012828c5511c5e41443028322a16b23843b88f63211b48d43ed4d2984421e8c024858e9a0b32242ab82510fce23b43b881af1d0e3414415836d00f634a48de507591b2235c1fc923ca083236406990b4a00b23946c14ffd91ca0fd479a48c797ea065c3bf85df09d6231c02e4ffb8a3a19745fa87aa9feb0fe47584fd5800a023c72a807d0be6167a7e5cc4711952d8e3d88b629e4f1a7486f4af5924224745c58c13090a21fc1b287791cde2cac7358af498c333ec60649378efa318466a807124951f0649b86d081372b4c04d87c09d770d9c9974e4d8ebe304a71ccd0d20a5105677884149b8f111c22081b71d2d30c624284410afd2c066188b01185d15fe2bf8bee9b0327fc5718f3a9a233c8c3238c2b0a123192618cb011861310660c8b878db630225accf3b15c627fc8ff8bee968f1c9c348867e968b36c448f4b1da362048a53cc8e307ee3fd47fd81011c720db430684b9217123a611c853b110e1eea428c9a1238e110a2e1c90d1222170c0b9924c900b06f433d480380b2016c01480150455189631283028e671b6485e4701a7d6017208ec68b11c604746b2462580ea06f468885928c3b238c32d92bd0136005c6b28d810d01174e3528b448b7321448b24589844601722afc1e91ec9151e1288d0a8a6f14dc29d8c948a271c8c93e44d38eda29b2252c7790fe2218223ec1d70b6d11d67e38b4687931dc46b98c890942149a131c77b19b5049646d84f48027144c00985470b1103de35480f681f310140238ebb053d03de07b80471b8d) (q (ReplayFast.packedGroup 6 0x255c3e04c0591b62fb61b391ea882b31e4602841517da0d6463f8c671e524bda587cb0f03f1455e5f3915717b1434e47090d296cb0fd471a49378ef61df403647e98fd22d9449b847c99ab155c59347e98c1622c48f6807319aa1fa2163c4471e9a0b1a683cbbd06a2341a130c32104c1481e4a98c149a0f2e846838c129daf24f460d4e898ffa3a225dbcbb70d8133ce5c18bbd07c22e82454c75d19e513fe6048b83177a13fc60648a7914e22a48984ecf8032005c4718ecf0d2a15241fa867b0d0206f476b4e898eee4b5a51fca3f177920261258d0a8e6b1cd445880751d111cd639a8808a3d70d8c1b492a52119477e3b887791cbd16662cc925098a749cc61f44a3814e01b2081c4a317dd00e6081803898a331143868c52816f02dc628489f8d2a1fbc2a8889f0c2220aa8e9c51d0f55062e2f18bf503150b961b584d5068e0b94220434786d60d1c189844087070e0c323510b8ef2442a8e6c8831d21423684687d4a0670d9c8194d3187fe34c28e3c5b300d9468e07483df14c2280c7a441f383e64cba711ce231c512dde3b8840104423ba415082f116ed462e34c88e31c8204043a2867e96ef08845bb51898aae285a59ac0190eee2cd2525ca4b0d7d45ae3d2851b00b9458e1b390e786d201b2862c0c700d943062ba9304a13f100c3559186a137037c7b6509191ae23647f4507f91c63bd2819c36506d248ac275806c9ef3100c7bc502f8fc615da540ca811e9a07dc1b9c37300d9407e30681bd22613ebe1f992b29f1b1a845a54f8583120a4a7bec773206e36547bd83730a3a01b25ddcbbb1ef50a460d787db1eca4e0c1484f75a43640ba307c0151c1a41fc30788b09e73439c4864f2591c21fcc1fa86a7121117ae44385eb11753b963ae876304853af60748d0e9d5f01d48c4450192c214046594dc386ca111a6ddc91f1b521fda6d9c8350c1620e26bdc8a31e4935ae1f68d4e9a5f12a475e4d058d4a100c068813c99f3238c2ac840f0b25328603a80770979308e6508dd69843309c6158c2104ce308a66dc447088206dc25f4c9b910a418a0c5c4431936062c02e4ccf8d3a201432c8feb199703240364cc1a27a332c0364cbfa282449a658c6291e46190c28280b9015e3dd261bc2c31f192eae3b38f7c961b148c6974327a262095492f88a5064d244e3938f8491431df412a8f390fad22663bd855710f74f14391882ba60243149e24805a4624a2a3e6c7a70f4a088c292805c8cef034c327c6ff0cb107fe4768771033e39ac0ff4555a262096ca144345881e0d2a144c7e7068907fe402864e83bf35ec32441339e461b6c489403b87f2077c061803b00da0d9c930403b8076077c03780f712a221a457790c10ef2155c277813305ea0e4404081ff197e238441d8b0d205e4f041608c3683ff1de43e888dc826700ec2aa84ef03be25444348aef00de0fe441e8ba5026621fc45088a50f8a1f4c898829d0532072409a83411a3e21f404085dd205e3c646408c83123a2b8469e904d121904ce1fc8ba50076077c3bc82890fae0e6c277855500321de44a883f906ca20ec56081ff11321f3419d8132851300ec2778019049e462c1b281fe8077077c061806f01ee25444348aef21821de41fc8289114621ec5d287df049600ec2d7812507350a260ef80c300de03dc4a8886915de43043bc83f90cee21ec5d287d50fbe1fc4127824b051200ec415913123062b1c3498b0d98762c045868c80974b23641cd487b85ea084c43e806d0bb213d233bc1df018601bc07b895110d22bbc860877907f2209445291310cee236427a839b042601b233bc77907f219dc1cd8125247519de3bc91a2851b228c13cc8a52261077e0ea83f912a221a481585d907462bbc8b58081225601bc07b8779107a09e419d828d04f60a2c3eb87db035e04dc0a0887f1142209c26491310c9619dc0dd81b5088a077c5808c8110f6320c586927284ff1f5413f87de961b31ec631904d1d3e30a213cc3f909aa45fc13c839c9133489418e849b893644c213cc4850ef20d9413c9225107621fc4508957190221ee641904d12d521a602c805708e60334977887c9057093c1418bab22611fb68c18d6a8f934a9480f85bd1ad51c063eb81af1161193e4768367254a1a022dec1bf1d5d0d163b8923c80df2544037428f910631ea038c62f1a0901be03881c50bc2178c1478d270bb20fe4037845f0b7a092c109877d073e464c0fd834510ea209c4ca8cc12782237447788ed11310d163f68345053116f6037845f00e207142f08d270bc617641fc806d0ef6336c27a88690aaa4a940688399009613242de864f0fda32c2327c87519824f0444c45bd87f21fc45d244c991de4a7494a406f80e207142f085d907f20e741cd80cb042601b43bd84f509921f2446e406d80da01ba264c0710ef6339403881c50bc2349c1fc8acd0bb21dec66d85e3073a032c1cd821309ea4a9402590ab0aaa44c44ac8875198220540cd84d70b76237447787d1205e20ec81e849b1c92050c6418b75169e31ec6148b9518ae2fa462580e90e1a18bc67d8f6d0062298c4468993149a29248194479937e070a1a1cd9f1a363f94586866c838b0fe479e92710e0101c61fc88db11b20d9c1b48071105611e44a881c50a3a178443d902b01a20e4426441c592a201c423c88d906d20d9c46d882b07f2) (ReplayFast.packedGroup 6 0x7ec10d821526a907de088886724350446064801510ba3bc41df8867125a09c43b9811108ea20ec81e8fc703ee3cbc03a871d0da62f541438f5b26a911d606488a31d3a0042088c2bf0e550326433892d04e22bbc3b98111215a38ec98a804300da057406486d51a5a437c32e8b03243620943398c4722620b2c4928ed311b2029a021c5b30a3a010a088c85d1de20efc433892d04e21dcc088806d227a16cc261870b0e3611d4452873508f6339c4778e8726a91cd65638c470fb111ee1388ef10a62320c6008c3b18962fa471c8b368223219c496931515de05741df86d5104a218c42e827110ca20f43b9815d125a1b443908ef10e361c2c23d88d911de1cd406380a70222074453f81990afe112c640871f19051cd66408bcf190630045f4848908a21c7a23dd1311de223745cc9418877f219c496827115de218c3b983bf002a05743688ccf00fe23844e988dd013e255c3a2847b03310efe433892d0ee60efc036913d0b66130c667807f11c21f8c235872a877f2bbc39a83bf0e9201fc0698f268e930d9c3b98ce48e6b219c49688650ee61f74793807f11c21f8c79b88dc877f219c4968aef0daa1b4498a921b104a1c2c38d91310e6a1d2403f8e3b077e3c9a3a4c01904aa3d4a1dfc0a910ce24b498a82711de2218c42e883d01b2411446593831ec6255c0b783bf17791cd64729034877f0ad42bf82d315c6350c4ff8b0884e3219c577815f04e20efc01b92491c763c9c66780c920fa30da1dfcef1190629bc390871d15de057c433892d22621b542d9886515024964431870b183220f42d9882906e61124223848508961c7a138caef02be219c39a88290dae219c39a882715de057c43290f306ca3d347788271226235141df8d510c1a36546c38ded0f2a42046d183fd0f3e1f6447947358ee63e8c74743bf8ee60d947788fdd1b2a219457790f31c323c4c0ca912b077e3aba1b9c37106e51cbe0ea86a90eb118ee89888a31b49174e467890d0c761e2a262c8d711b60f4c0fa8fa083631c344448fe48227034420186a5010606447238d050362174c262811315be0da42928acd12620e7a2e9cd0508061a9472381b10ba64b4408946ed81a24dea366d05b15c51a668498b0520ce20ca331c0df19f517f61a882091c1114b63f78fbd01ba03ee07d9284898b100c34c91070ea2391a20ac9370f7e03ec980407b91c20fdc34c8f7f1916156403d81bf082a236c590407b915e01ea20ac699191615647bf81bf1642149c1b6836f0f910f1694d84a10fb60d141e28f5880f74a9433c807a807b00f406e43f5a492195432c92e50a3e1f72115c953004e252443a89b104550bbe76e83f51bfd08ae01382ef081610041154399901e2b8a177c2ef004e1a7479388cb0dd2242446c88e5078e4b9404e839927d62dec809851900d90e66013841511961ba497292f912920a1477881cb12ae313c27b8f270d3a4d7c8fc902506a20e6426286cf0e8a3ae42ae8c7918fe31c46338c2d1102478a262d0931d5617fc02386ec87334d7c7568c8518ee319463e936118de43446ce86630bf90bbe7788949050a009c43a88cb0012105462784f726be3ab41778c8518ee319463e936118de0e648fc90d11b3a478c3318c210bfa32f43664399804e252443a88cb001210543748f270d3a0a142968401200a0f1c75890f3284a147c385922085df252443a80271196002479386e9078e4b940b2809d05de14b420083991d6243cca12851f0a321c74025806d1b7244c2177c027129221d446580091e4e1ba4142935f08964b944ab8415032640942628483121e102c1778ad505423884023938a8d9b0d440e544158dd21a74471871b23aa347c82143f58e1614c42c94285804e1a741424319a0061e4a176c8db1d2624da050c7f107ea0282169ca3f17ad0a1601390d3021608ae79388cb0dd243aa085c6a5081638d2013c027081601fc3558e3481bb227c6b840a185a63754176822a804f254c3a4807f1de2009c4a4895701423c9406e86a71f6503769af8c191f621cba050c0a112ae25249af8749177a303c6048b83180e142460580bb0c4e39344af40a181ba01fc47086910e36359c0b180a081bb3bc4013807f01ba042c00c831911c21fc41428b270a96105449b8995045e1d2475a89490d9a31dc5cb8c7d17d639645e8888324391b36778802701ba006403f828502160c6447087f1164e152c20a894926be1d2436689570e5f15fc6dd8bee8d9b01fc47087f101ba3bc4085801906320a140138b270a96105421bc9571f610a16778807f01ba042c00c8319004e1d2475a89370fe2238443f8285086e093c397854b0096105414f829b07b2101c0fe91d91e750a1603f88e10fe21fa449b8ef1004e130c45880750e960a1436693590da50c6603f89370fe23bc401387cf1ae601d403988b08217006449b87f111c24a9466a84370fb6094439a40dd80fe24dc4a4935f0e921fc44708ef100da39ec12587d711620c6451d807300fe01b412589370fe2238406e86911a16359c025810b07ea0a7a06ec07f0fe2238449b806d04961f5c43f8e7b1de2009c06e810d12ae1a9c03d8fb30afe247c5718ae113fe34f48a88b088e931f04200807f21a623843f889530e7e1a9c3a4804b25be01b436787e99de2169c3f447c1880201fc8698ef1004e25241b4873f0e92))) (q (ReplayFast.packedGroup 6 0x218c49e80c710ce2bbc432885d027e2c5460c83f1092e08cc92c8185068e135209fc0c723ca032409f81d1002220f42494663960e1922249d1af09260fc45c18c0d017632fa249c8e5156d0746064813f235e239449e80c710ca21744758c0907e208cc6a78dcf201904fe0a5885d010618ec064801115de20f43b9867301e21b6c8938ad515ae2b3c6d08e21156a346c09f805f012607447428b9e83a32214249413f971e0fdc35581d11c8204fc3318c4489270e9482e88bd0656160c01ac18300be25ac48e81ad092628840348035133519ce41e8011017632fc078463b927a05ba143c69d1615071e36d89768193255c49e8c1b10c624f441e885d0022031c0648111038e15fc60a8485182230344428ba117ae301c11c8287181612ee831853d1ca50a1e57786ff10ce345c4648cce838f306c7db8c11177a2e845eb835107b6071a088cc15022212ec60c8c1b182230344428c0917422f5c6038c41224e08e44b68ad50ace4822064c85d127a218c063801115de20f431d80c909ee305414384bb98322ef460d8c11110a30346048b3115f62e845eb857b1882449c247835104720f6c8fd8b2512da2b543b48767084629644ff89610c9202348ba428790ba218c063893d15de18ec60a8011107a0a1a064c85d182a217443180c7127a2bbc41e80110c7603243b987fb1ef61ea40f681eb097612147c28c30897720f44318011050d032606484ba8c77148c88e86a11b7e1032064cc1b1832502c2bf88eb121e032497a8acf110a3dba2bdcc0d0c52302224acbc51cae2fda23dc7fb1f19043e88a810e88eb2834a01866b1bba03a45c240c7927a031a1e1c6ff199d0f065c18ba107be2f5a1d9c21b03f509c67358b2b00d9031e3b9893f12ae1dcc06388651ff20044577885d20fe09c460d8c0d16860da63868c0a856b24143ac428798363044442891f15c234f460c8c0d224e3022138c0d30dfe1a748bb8494818f031c577869d0ced07967f28c0a818f218c008885d107a031c1b189570afe044660d8c1901922e1c60640c7818e218c008885d107a1dcc7f481111a72255c7f481111a462adc0f2823798fa32146268c6f18b2448c61541e59fd2044455b89090d56348c49f857f18360ecc0f280c882230f641fe83eb0afe306c60c80c902d204440f2c6db181904464a6811082d34bd461a40c99f6e25aa063c86300222bbc42e883d11b2238c47280c90db22fd40ca9081073a1e8c1fe88ff0afe306c58580931832031c4b5888518a1032646c801115de2194431885d107a23e487687a3238a23647d28957019105766428c0317d631345da91a3172d032647288e30afe306c60c80c70e1631440648615012622147278f3a819323dc3ac40c791ca238c46c82b50e3e2b8c2258da11ef205f2053c77311da23740b490e6808723bc81f903900d900ce4a0863a805f23c44578ecd00d900464318ef104e2219c577885d107a24b41df80c9002200bc8568e3b262a31ec019804322620bec5e78c81169e320c58b8b75180231b46258c29172a463c442853d15aa2b3c6d08e211a363f2429f87bb1b2e456441081e3227d010e4968f748067219c138802f008600441df80c9003624b47788aef10ca1dcc65680d30f4600cc036836716de05a41d088f303120f0481386d48067034c778815d06d239ac87680a7078623ca017c3bf10ba31ec01983d900220efc77880c90036218c42e8867125a09c4577816d10ca20f43b98c81169e320c58b8b75180230ec6368c4b005e22145e78c1724e2031c5d981e504220a1c48e8ae115ca34f455a90a11176189c2a08db10dc23f82108d0c906562b720f2cc4b0c4e3bc46418885169e14f47338287219208dc72940c790d2431c4f7804b13c100ce00883bf1876312c41e885d10c62bbc0b68ef104e20efc0648011018e00cc63d801b10ce24b443286271902320c58b8b75180231b40178885179e305c9388211050e24745718ae115ca368469e8ab503ca34ac8508cb314a222ec2a0861a850f2dd458b8ef119061c2c38b8715227a26240338acf1a36327c5f4836307ca0a1a108c237047e2ecc5f48221267d031e1df885d018e31ea008c867125a2bbc5fd871b00221b442d981f782ba01b2063c0c9077e31b41df8c3b077e09c46008ef1077e320c41e88631de209c41df80c919022bbc0fb801b10ce24b44428211123e2b8469e890f231e305c2258bcf06c60f945b7839d018e471c9e04211877e3bc4064883d10c61ac41388c81110a2bbc0fb801b10ce24b44328773091a122c5a78b75182e084456a8acf1c42346c48e870b227a36146c68661005e2f3c1b183e524e20a1e5b790c5073908465ba8b17169e05b469590a1231e3d745e783cb1896189c2a041f79802320c5f483590912241c641411197e630e461f8c5317b630d41ac890680230efc0648867125a09c47788aef10ca218c42e877317f61c6c98a921b10521b4400887dd031206144ad811103ee2364108828708ea086c9aa447583f6469413088951b550a1e10a93f08423256c53f86930eb202249aa84051e2907de38d86d100323bc40b481f7089e1a4c878867b0eb215ec7dd840526a907de33f91350d0904463b982108193217477883bf04e21dcc06481110b6220a441281f700220a1c476816917324d52143c01104aa00647788e3311b2) (q (ReplayFast.packedGroup 6 0x1e2c7a488cf0259028e60c8ad515c6243459b8c9f0db212543858fb11ace44f446e8b33014504f660485091d3629644ff8fb90f1609a446791ff025b037c6b3813d092a29a2094c949022224f40968957025208963f8825c825324f42be893d025a0444406807b0d221054041809311c6306476b8129176a03fc5eb8c0f180e2e845de884f04120f6c1128b63275a4a6422590370aae0b346f48fd10e361d1423292fb028211140c3873682530444096880d00f63b5c5eb83d90d220444096880d082a306404988e302524d7c6078c07044b2d9c57d8b3117422ef47d88c1304120d446478e6904aa2d8a094c07b0d22238c9d690370aae4f14980870b0e361c9c2aa812925321194006883b107a29742c8924719323032096c9571292306449e86910222255c471894912122e0404991d5025a303c1ec8c1b17ae301c5de8dcb06a24f945b38afb16622e8411282091f62304c5b1912f191e095622c8a8d151e346c5588fc503f222ec421848f2331089644c81ed8ef24eb2096c3d90126238c3f08eb50afe2c5409687f7109e1b9a096cad51a7a27cc5758fc518350446049869111c624f492d88d312ae25245c081110ee221ec44c855916f607b409686d90e7248c433f80ff21f644c465a821904aa20f4a118e710afe21fc19c412d91c6252434889090ee2226443d855907b2255c759812d0152033c0628727100a32d410c883d28462ab20f6c8d311c61a44049925b170204443b88899044a33b40f688dc91fb064c222412d8d22238c33f812d0569044647186911292255c49e857d02221c6c87886e900fd044647e8111107a2f3c3b98b6a91fb30647be8c1b1822303460988fd17ae444c6838a9b0d664482469c8e30d22496c041895712062ed406f810111a52806175844491a724f460d87e3177a1e147db8f8717422f5c11c83db06a20ec45cf8a010e162a7c46981a8979f502460c4bb59b5e19fa2bec57d0fc12e7e7028ae313fe0ec473c8c10972f2a9c35c8b50970f112c22884410fc1249e192892696f7374c0444b4385222d0c03b807304aa24946fc84e91ef52d0e7b8829096431b6c6584b1fa3ca2f3a58ec1011c3a3ef404140af9d3629643c58647015e32aa584c7e112ae3522583c77b020d1cce5478d3d0f16243427b87328e1f18bc38780e70cd52ba60a1807c95bf1c8c9024add91e21c9c8814acd8bbe447a563c3e915992a0636f8f02944323b45104a6f94de4a8253cc72d0e5244c2537c959163d134e1ad84d281f723b4980867b01fe03ec1a24a518e2e454a51fc49f094244c2495c36312551cde39b81b500291cde6f581b502d505a6470807f11c6237c6388c6f02d21cec62891fa8aeb1cdc32a85752705288634385590cf516e64be85b904161e4a2fcc5f9079d006e3f3801a912f225c68c48618d3e197a005c789001512963f88861094a2e041b6836300960282021c77900852836114811293c31a741cb82230f46274e918865e899f1e9c3e6822304360f0a0c8c3eb15960d8c08586a50dda2ba404182f30322391c02e84cf12924c1a4afc3eb06c6238412b895e93370d8c4708b6111ba1dec036495f879e34044a6c1bb021924de89e90df12632ccc03649078d4a45ba47fc7ef01b9129606c84a491f31c546aa48f78aa21c6c9e248eb9bc6286c64d48d38a621eea457c77500d9227e08e865a912b07f46f9480f965e335a3d9c8d10f660ec21d5c203101e0eaa429c853040e3ee2444d19f216e093483c46958d2a238c6ae80491c5e15443a181a890c718a436086bf1faa053c032859e8cf31c2c33c9387123921763f383c9228920861ab80b50711203e46788d31e3d14067e6878d0f16080c28047e98ef61df49e544f18f7e13c23e7caef0f99192e3438d670e361ba432593968f93463c87489728f831a2491147958446148453f475d837a4a623a5c69f0cb21d267f580c48e6b022430087230cf51ad65a886b5121919ce2b386428c4b2c7432244199106106230ec81519c111d633084748bd71d742f5458580323a2225bc36d1b690ece1b383b2807f3bc401f436f86d634ba06cd2bb01970db406c406d819601b20adc15b00d905560aa806c82c305840364107820e01b2060c0c100d90316062806c8187030c036416782ce01b204fc09f00d9028e051806c813b027403640d986de01b2045c08b00d9005e00b80d881b7005c06d416b802e05aa00ac01502d5043600a810c892b31046064493a2823cc223dc54d0d2e19f21a3c6210a9a161211bc0cf0dfe36b2014c01110c6217441e813f005224f4494809312ae306c6088885181a302c620870d23f506161b98d9480530324348885d12ae238c0148d94827f03243fe80c715de04fc0c291d50d1618747fe811d0dfe1894581418590ce2bbca0d80c9027e031c008886715de218c42e883d12ae1bfc34e83c30cb2459c7fe893d0152064c61b82d3046e05bc6a18495030a18bc5e14185981606140e8c70d181906167028ae31b4211d209fc7fd1f19032609f847b12ae218c60c877310ba2bbc008893d019204fc74289570c76031c433883d03a20f0c1a3818483a312dc0e8870d178a017c5fb4185802a1a7437f88e51606061453c8593256e063430082b4868f03243b9885d1d0a255c31d80c7107a1c2c0e8d40b1dc638120c2c68b16161e74484413f8192) (ReplayFast.packedGroup 6 0x3cc42788f22849b1a2c47185930d0206f41264415818a1962207c8351072182c2da41698db61c343a3412f82d218e4097840f12ae05bc04981690c7204bc8d7841508f608a460680370d5b35243f0447b80fe0ce220aca9911c201fc606440f8d5a316403f803711c208a44978b1482d3255c60486ad12ae46bc29191b10ff61054911412f8c7218a40b78093010a46bc3f5840f1252210436d8e61159e346c549812f08f6238c0b48bc3236e1d94839447ba35e024c356892f20ee0952097c6ad0ff61dc482a9187025e302a207c093235e2c6c114909112521b6c4ab8254825f23842a89051064604bc207847a915f100479a48a981ce038c64a4895983e31346178e9f188507a63d481e91ef522263458eb3159a196a401cd710ac239fc3f4873916051fde31490be8fdb36c47f2479999ca1e5e3bd877d00d90cc61988cfa8273031409c47919406331a3a8c509230a189c37086e30ea22b5474d80af10a625f23a8c62700ce42844c480af1eba1c5c999408592ae24f404246e78d3a26c4484457b93361e5a1b7c8e506d62cac4728e85207233040b3836f0daa2c44898920d11cd15be5f38be51c7e2f8a2aac69111c606a4340872724e914a63f18f5e89e302a42784527a2c623721ddc8e30ef223748b18bed0b66155c1dd812489e3112c1b044b7896e3d3436886d50c1244c225bc1651999091e03b82471681120e44190fc88ff409442844659cc2394471f441597ae2ef41a88c170eee1dd43b8875b0caa196c58580a9018a4f2c04e82d3082a11943d687fd0ff6369c4ed446591b620f45fa85e310e2017460c82eb088e350a20ac8d7182e1dd43bb865b018a0b4c04e86550db22c2c5de877311b607f43cc8909081a087c3818c190906404416387e0854f0a6c11182a70cb60e7428e916285370e7c14d83a2817f02fc0018a72871f167c35f438592a64f921bacd1f15c6302c60d8375181a1c348318fe5171621fc242836512a630548b281f9208e39bc437846b04b50dd660d837512a6097a1bacae316aa1f841b28ce512a6459212fcc0b183630544708b3115f62d9c38587150e2e252460c825f17de0dd456a8ae3219226240338c091e4e1a746c189091e760e3c7d88779166609c21bacc1511c23a6c1ba8363200a1a743538c0923be23721bacda113fe1c2c12f8bef11c22f5c1ac83751812189c4f3875b070a24243558b8313ca03a4298910f23fd0e161ec8403137a2e0a1bacbd70e16097c5f788e10d3a2bfc8698b83078226f212fc365006e3c9c37488cb1a5a4cbc12f809c86c30d8c8bd429b91b63fec8b1425d8eee22ba112c8db23a6458a094c6db1d3d047610f829a80f3028c348812900f21ce437d86ff1aca164c03090e30cb501e6094894912ae028c025869111c624f485e8b030152409411284e90a52016402d8803165a46749e58d65023a2d1c385929304ba1fc45b28ddb049e0b4c9af829b1fb201e422287e106ea07e45708d3d06c10dd66428e5717a5097685e822509d22c0c05181290a5201648ce93cb023a238c5a39293127a027c833909312ae306c4ab8bbd12ae33cc6b288e3168e42f42748b030152097420687910f7e2c2434893ac84bb255c4a488e319a60f5c2548527063a30643f088372542395a112c0a302522c0c85e894912ae1a44471893d03521a041c287230e4e01640c991310606447c112882b04b908961129025015233cc40682cb1016229451d844518324d7c1ba87e0870b45bc8ce93d286eb395c58f424d860649d4294865a82531a4433b80a30096238c09481a90d021c8c3938739257244c4581830307d60d8c6c1824d101a096470b87e9124e3f42126c24d23920c5c14b821d0426017428c8106825325244ab893d02520972174c95704b904a634881291132458c1ba82e916050dd6348889922c61bec294865b05d34cbc03641298d22028c025890302524ae432d865524620ba456e8375133620321bac36327d6420c1268249271d0ba63488949127a238c4ab838500ea13c412e855722c639b2094c0a321ca13a437d85db22c604a439184f11cd904a6348867712ae35945338b6c81471a44471812908060dd4051910725a203443a887390df63bfc8728592814704a41ba869111c625242018957012624f4051878524b6427c981808300fe105425b8c1b18320ce43b98bb505d2086c11187a121f601742d484f50a623ed479d8ae31c4230448f487ba85d3024c4ab81290d22238c4a480a324b6427c981807f0106105449e84b70afe306c60c833900520ba4201877307361eac8b193b3191a13a423b81a90e4622ca174c44b08fe088c7ce82e9276620dc43f8464896f100c08089d9233e32843f64415a13e238c348925b1292024c8c5841488cb12548b6441580fe105419c8c18882b0d944718d948673125412ad0591821028e4a48957183204a44a480a30806255c0498c0f181200dc24a884f006e0d944868ad51d362964603857b0a123ee444a8648825b1b6c64840a382520dd447189490806024c49e87e10146203403f856f025a072c1ac8255190a319c6168c7118b6213c45442558146252409ec95727c904b625b888881471a44094837512ae24f460d841502520dd43f8808300f61a4447189490fc2100c4ab8093181e301c5d08bd718323024427850901463a6c52c89ff027a)))) (q (q (ReplayFast.packedGroup 6 0x133414f82a10496490a533c49514bb475c4864a1b868600dc79d4a038f5213a467649e58dc23d3a4e5c6890a462c2a4e4c7ff04420e6c46d8dbd22c5268e3ff92389337056c02e49898d3e4a044b9c0cf100903f60ea83ed0d521ffc85480471e2a412407e89db00ba064c0ca904b226218847a0872e90bb036442e492d8ffe431a493c0d12326087494048f790b2032a45ac36b249d1be605d86f890b3145432a48178aae15523c3c10925311d7628a865a8e7b1de42ab87df0cf61d7434047098ef21f7c94c83d28d7721cc19745cf917a356474044b78ee63bb2245c36321fd10a68b181c4884f1dfc2d9801d263a24b21e1c3f91b1d0cfe34d8d6082ff01749188d5e82f71e943d38525042a087c1e1805c826f085410f8cce823312dc2d98372817f1a3c47b40978d3e1a4c19f402d826e04ec35480828037006c31d817a8037006c31d8c7a80371e1c31d84e3142635a469e845112160d4c1bb8417116a463c4888ef91aea20f42e7884f012e18e400d86b10dbe00b4753838b004202a46598969130a268c4f180bf02320f845a78c832586318c5d9877323821cf46148c4b0c5e00c47b48d0e805b006c5098d3d08a218ec3c388b51df235d4488918f0b9e138c36f8023130a278c42c86bb13960d4c1bb841714da00b4132935482a31dcc66b401b882e0ddc4858d3d0c761e1c45a918f107a213c2288911012e18e42e78d7509c635a41a98b1718ae4b0c63193550ee6006c3d381fd071605fc4f840979a7a138c31d8b170f0e22d461d806713ba26dc6688c83124e1144488918f142635a41a98001012e0e2c31e80b502a229b42148426812f008c69e918f109e114448885cf1aea3be42718a1306a625a44c282e11376272c4f18a6d041e216404b81dd2821054669e8cd108a224448c78a1306a618f405a8a6d02a2069438444298916123440b84288e1325cc6c58709102d249e69e84510c7643bc488485988a20d4c2138e01060e01423c3c63b28011cf636c8b03209915d639e85748eaf2d3c58b8c9485c30b844e4802c8c771a5431d4407880e3cd234ac95712a61a5434e8d691a7a11441bb8c15231e244477c884f107a1b646098c0f1fd61dcc3ab805f0ffa3ff43d382d3042a10523abc37719fe07f43d387fd1a911c2603181508d2b255c34a8d3d0e124c34903470980fe23843d78d691a7a114420b8c0f1f0e1dc44a98c15231e3be441e8c130a521e9c0fe8b2f1d4e4ecc1ec8ab68d2b03c40a58d3d08a23cc2271c4e316e912963bc84a4805b1e1c016464d8a2a45bc32d463f801a44c22fbc16f190515f63348f970da9140e1b1910a88f70d8c99e41458f4a051443c440f8a8617c42fb86be872f1d8c1af89c486eb23bc70b8f7707a10da6374864c856b00643c0840e84bf0bcc0c9805c8453032c98841d182ce1b5482f84b682fb0ad43f783b902de074421b8779120605bc15a82290d2a255c3f7899b0d4e23840be837483a30ad4114869512ae1fbc4cd816f04be0d0c571817d9b42302c0e8817c8687063c48e425f82de00dc12f42b592ae037412ad3e502dd07ce42c8a9115f102de62780b718a21c341338c5882bb1b04427890d159e346c56a8a59123a2484187888b034a324c522815d0b7e140c2cf415d992219240478fcc82ab0f7c4de40dd92ae00d2064ceb5173500d63fd815502ba00d43b980dd019201fc12a4035929205740aa81f31b9e1034024816f086e0ad403f8bbd18320e9460a8c13181a302436d88411cc22b545678e211a362d9c5d08c111d0600d20aec1f302aa01244a487fb02de05742be803706d20d0c5e68bc117862f1455c8bcb15260e4e6d4912686d3316463e8c4d18ee2a4c5718a591b424fbc77e84f70a623f8a1a1cc0b182a12546068c091706304c6f18a1b152505760aa816f0d5a1dcc742815503e61fec0b78bbd081a017c3f0803702ba095401488e1156d09563b9892682bb25240aa81f3081a1a9c8c3825482ab07cc02487fb02de266c0aa843702ba01fc01b82b504bf1f846788ae31b4201fc12f817c82bb05543fd8949133607cc024815d056a09561a18255183211ec62a434398320ce461c425598321b6c12a8c14856b238c3fd877120a105760b7815d031f0da4606415d82aa05bc0f987fb13362c3a0aac7fb1336262475d87fb1292266c31f857f03e6012435389db1312238455b83b90ee605bc48190b50a62152c2a8854f243e2c040ae82b50742063c111805d02aa44c4452846b106a20f46058c19092a15fc4868343159d0ad63b98397218a2bbc3d3418f8092276c1dc875682bb2c043b9816f08960e4c38487a90f4e430441e8aef031e0ad4385871f02b91d5e3b983a104462cbc02e8d290e9a1d5c0cc463f8ff6266c4c487730c7d276e31185210b1d266e353900493131dcc06487fb0f4e1e94111821b1336148402e85171d5e2624879815b1c9126260f983c102de26243f0499b80fe2fe49b249898afe1f6e5d08bd718223edc7b541f392921fec097877303e608a4064807f0f4e1e9429085171ff2103c597903d00ee2fe20f9c9890ff646bc4a4812f03e6152c47081850af907ce4708773216a07cc3ed4989929204bc3b987fb019201fc493c7a70f4a2afc2908517081d240e672807e91cf0dcc46e43b986c60ee48b148d38a3a0612153c0d1054d1fae228906e89e3) (q (ReplayFast.packedGroup 6 0x15e2108c88d0421064601f9036822706440894401911622ca050cb610141007e00f8570853b2d845cf413589de2f9a063c03f0ffa16142008221115e0a740258135213e464496c83a322c62d243d482f70a36031c43c431584be108a01ac953006a1fec35085230b16163c3a690bc853b08843fe8401053a0a8418a8b7720ae37f44a14be78aa64d925f2c12506e51d4e1b28d08848313e44e782408abf1dc42af87a6848b1d4c1224bdba36a14940e24bd587be330a5e9cfc7106e1f1c7ca4bd187be26f47128f90979f03a46d08c60929b33e4125824f20f244c40828d6486db0db44a646018196041c7d0458b8a46162c2c786012266488a5e2c6a508060a9a5e0cb870b3d2a66521825493971ffc84489cb10e22a620a8c01102a1203e008880e976b1dcc3e74bb386ce4c3a563c363158d2ea61ff92d28f7f23b43df8ba8975b01b432c4ba9a5aa2372492c07700e62492482c9050cb52e7e0508cbd00952e1e52288b285e303441ff82210535018633f8f5500c10476178811c8b13162499f4b5181a60974901805c8ff3033c0cc4563837a158a2f8d16319ed17362f087a3267d16de3b288850ff224745718ae11c422a9c3da85f116a1134637485cd0b6e17fc03a875909a248422e6c6e90b9915f60b3857c851f02141474b758eea1ddc0614b4191de3a1a57cc07707da28fc6c84a7984260f0a538c18112f9181e53c86070b252396537890c851f0a3c63a48e3990237d463148e18a3a0614972484d890a3c82425c84d1096095246fca4908aa015246bc9cf09f118965d9925717d1173e87d867e89bb086c26e45c3978618bc5e240c981921f8224ad18518b908b611c804107be29644eb8e2104ea09dc76f82d9164102e61ef8ab315aa2b8c8308911193e2be40bc80b90c4904be5388ad515c61b0435f8b370b8500fe4ab85cf181204bc01f8c0c825f2dd42e7803f1682237c0b788e311ca238446c88d7173e12140c7857f1816252460c849517522ef44bb8b8312a63edc9f290cd23f61fec06e812f08962e1c41e804708164384851822c973f252446f816f11c6302c3868afb173e2dd401f85cf16022d0447088d7183212545d48bbd06a2254c60a8fb727ca43348fd91f30ff6037422c8457107a21543b487670f4a1e9c12a895d0a2e08540454ba996ea173c46f816f11c2236446b895327ca3fa40be4ba792a647e25d1c95d04a92e7e4708c109737130c12a4b7b812630444428b01181630345d08c070e1a08e429e8ea496eb00fc46f88e311c2254c0498c1102de30346059123180d173e4a985ce84e709cc67d45cf91be05bc47089570b9e25249f245cf9fa6255c01f88df02de238c47088d70b9e1ff40bd8029010a32941a145cf92ae238c6058fd311c2255c46f803f168205bc4718c11012622141a18ae31c4239e499587ba89b32e9c5d48bad1762448c5d140b7989e1c3405b8c5486bb13641ae44e389b2138c2e7475789c61d5a170c4e305c102be26c80ae8b8f138c2e348a989b2138c45445b989c616e25b6c4d909c6384a3a8c4e309b21d422ccc4e309b21662280c4e309b214025b5c4d909c6366a29bc4d909c614da590c4d909c62c8259cc4d909c62ce22e1c4e30b850dee27184d906f52d9e27193f6890f1364271848696b313642718eb680cf138c0334b4f89b23d5a4bfc4e312fd2a2e2718a8a8ad7138c26c856a9637138c68a4a7b89c613646c6441989c6136420c414789b2138c0a349f189b232aa449c4d909c6224a288c4d909c614424d8c4d909c63d2a155c4d909c60aaa4d3c4d91f05108e26c84229327138c53d444d89c611324c6c4d91f11261626c8fcc930713642718f689303138c26c8f5c92fb138c4f8496989b2138c4d3496789b2259a4b0c4d912c1259626c896492bb13644ae48b389b2138c64944f989b2138c4c644c389c613e21dfc4d909c6264a1ccc4d909c6260a034c4d909c601a217ac4e312d10bae271898480ab138c02a426189c6260212fc4e319650956271897c83f7138c64b403f91c6238401f88df11ca236446b8b1b1e4e232c34e825f25ca0f1c0b28255107a459c17b82f505d611041308feb12ae027497d81fa84c3232c27b816f045609847c981670cd21454261870b09320e64834425591c6238401f88cb1636097c972869d1e4e26c44ab83bf12a609521dfc1871fd6201465a809c84ab23844a488df04a9097e470894911be05bc4a9813d12a623844718b1b262a00fc4658f2711be05bc46c88d7077e3f2c292817b02a2133c55f825f106a22cc8708b0896832394598c95717ad2c6e374803e929b0f4c4a683ce962f48c45814b158c5e1c348d14affa7ea3002019c7f30ef200ca13cc8ed1af609e24e4c3f9139107268b18afe8277072407f813a961f1cdc3404b07818643ec09d4aff81860e72189c3131b912be627189111a563452212c0192455068e212842b02e6068a0aec4e309b21b6c314884f1e7224345678d1b144a38440ae475da2c61a8c068875c95d71c8c3939130959b33ec1d48fe4957321fc64f4a218e4628822a3c5510fe60fb42a38c231c1a2c1a55bc3ed16b12ab63f985510d2e03ea54ccff7043e1c0a366c6cd19350d761ad835c911f223c8ca84df02612a4616182bb02c2055c2d4805c94e70e5460c4a69a43e2bca266c7790faa46b42ad8af2853f) (ReplayFast.packedGroup 6 0x18e40138029006e2c22014c0110052255c603402981e21b6c3148027016e00a400880bf12ae028205fc6db0c522f1c74f8bcc814318e4485817714ce3a7c56a8b8d14b23782013c011016e012c0138029127a05bc48580a1027902de01380290022242c31c893d02de1aac4a98093014602dc2528b6501e2308425686db2246125205bc011004e254c051809312ae2e04014893d02de20345fd8b08804f255c013403d80621d42013c953177a009c01480110c7224f40b78c15007a028c05b8037100e03c205bc0110052009c5de803d01461aac4858639127a05bc3f08c250c76102c5708e35171601fc05b403d927a18e460a816f05a602fc03f80370ef21f8475a857f0c7627f457080c9075a327c01e805e81932f845bf884f0176350a05fc011121618e40788a670db62b5452c88fa807b21fc1178994804f00a449e816f0c72254c01e86db01e200dc01386ac807b305452e8ad51d36004472f4029927a05bc01e80f10db603744a98957182a02fc01482e3159e346c5fb870b1822304c0d4853108c900a605f80f50022037401f869112a6028c064895705a61ff401e80f10db624f40b78773005209f43d387e11f863ad42bf81fd202234f47e28bb8817f00fc06e869112a603d431c80c912ae305479a80110b0a1ff4051803d01e21dc444c887b017e280c3e981fd02fa09e40828b4682fb1b6c31c82e306722ee40be8b7e86732b544f982d3177a0d448f842e39cc2304a064c01101ba1a444a980a301ea03244ab840d230d032600880dd12a6028c07a803d01e21b6c49e816f019209f421b84ff0e261c4419c8ad515c63cc448693af08de0b8c22c842d091e130c2aa8b13109631ca2aacd2b1cc2262a19cc01101ba24f40b7890b0c7200f407880f512a6028c064827d086e13fc38581a90a6238842b7855512ae0ce22aac6db0c52296460c8b93184e2ec41168c6a89ff1b6c3148731113a2b8c5708a591a7a30644868e61085a2ebc5c8427d807e254c49e87730052239c09a855481bb254c07a803d01e209f406e857284fb24f40b7803f12ae1d3c49740dd81ea00f4008863901ba024c008808301e21b6c49e816f04fa160c44288eb22463db42fa8c0701be371213ecbbf22462f2207ac93d01ea1f8c27f87f5007a03c4008816f0126255c13e45f597122e148918b8e89ff03d43fe87f5007a03c40088639007e242c4ab80a319e647942fa84fe81eb00f4078895701ea2ef401f895312ae24f43488ffd170205bc02f87e10beb0dac6ca8b8302fb02ec60a8c13108232fa07ac95717020e9401e80f1002224f40b7817d12a6305407a827d980e302c8918c1082fb00f46798bbd01e21b6c314893d02de05f45c18c0b0e1a378c2fa8a5482fb18e4485841709fd00f631c8957007a00dc3f0893d02de254c6a440dd8ee21f8c01f8b42807b254c01e40bf8ee21f8c01f8f5b1ec609f4501403d8c7200dc4ab940b0fc20044294807f127a05bc042803d15c203d479d403d921634f431d8cba8023242c31c893d02de00fc353803d1586254c06e89570f7205f433180f100fe00dc05f87e10022286c570863b177900463b8803f10fe10dc7ad801104fa335a331c90b0d4e24f401e8957007e254c31c817d01ba1ee460a816f183a1b6c4978ecf0cc63f0c73081851825198e01f893d121618e401e87fb0d4e254c06e895702fa1b6c60e8bbd0c522b0c1ec8ad5159e29644f9897706a227145c191f10eb602ec3314977927a1a9c01e89530c7203744ab87b917ad24be5de8b830db6302c4bb8bd6807b254c4858639127a1a9c0be8957177a242c31c893d0d4e05f401e895728161f8401f8c25125e2e0c60a8353017624f40b7890b27ca303c5b2884f05a62bf2612cb0902dd00f64ab893d02de18e401e8953006e03c44038c1497f70dac49e816f0c7200dc07886db0c52242c52e8acf1a362894605870d1fca418c5fd86bf0d82121443f87790b22050c419844316e2432a403c6db0c52297456a8a591832302c60782e98e1a05720bec03f1aba05f201ec953121618e449e816f007a255c9f2880712ae3094353803f0aa22ab49808c9d16ca226422787430e461c9c1b988dd1e3644c48928b2d1e9900f631c82e90fde00f2174c90b127a0ba2612c6a7127a00fc6ae895302f9308e71086b498330094010864897db2fb446e4c0da222190a2facd1b144a248448e830f0d7e1b040d285f516d5300e0f788dc8a5301fc3b8852882e3023c0b8814e97f7021472188e486bb166c1ae4bf78e6225548344beb966e34347b9480f8c4e213c5718ae11d3629646d08d3d0f16191c5f580668a5300dc008880f276614a24c0c45513012fce84b906116412ebe6128c69045a2eba4d5c3af1356047a491c691127a05bc01f81a90d021c2c06f8e6312452fbe0b0844297d740044f844a580fe12940134235911a08d47904be79cfe1d0c717479b8c36015452946e78dce232c3cd88dc817f02fc03f4035a4d200d25ddc5b5106d17ae54d8ab11aee3b7c2f58961209d07c618d81f0973f00fc8d34881990231d463d8c6d0eca220472e436786ce450a5bbc5a3007e1dc43f18bba90ef21dc4884b6193be22ca35ac84115522b5435a4b49816a02f45d149f5a2d23b6a4a1cad51cc10466379902902be04644fa4571819e15c22bcc3ed01b209449534571880a))) (q (q (ReplayFast.packedGroup 6 0x245400e413d9a7a29348a64103937205c206dc7f7187503260ea83e908be125c4ac82e4818f088445c923d0f5220f42f091630966145c28e84eb0152035c5ff86d512a2255c6408c3b197e315a05fcb7525b102e61a8830c816f01a44f6407f95362b84177403586ee242c49e816f006e1a74608807f12a630549f28ffd00be1f8401e80f111ea304c05c8035180e4e2c0518cf3016d00d634e8ffd127a00fc01a8ac4816f24f40b78c1112a600dc34e807f12164f947fe805f0fc200f447a8c13182a2e8407880b91bfe14c401f85652716028c3408b8301be010405b40b9953e388457286b50e6102de0b782ef15c62b844d78d3d023e2d5c171407f92a62f5c03f8ba107b6304411c8351127a05bc01b869d06ee00fc48593e51f6e017c79087e1090a00f407880b7027e1dcc05c81851fd6147437f92310f560aec1ea883502ea05aa05cc2c311922cb415a407f97ae0d4401b869d127a05bc1bb803f1216254c60a93e516ba01fc1698c13108202dc07890df007a02a46a140b798263edc60a8c1115f602e438680b7181502e642087311ece47ec5cb8ae0816f1d9438587130e221ad433d8e2113ce14c43de86350c6e07ea057c6e911963c9c1b78d6280ff1ff409f877302f500f634e803f0dd2232c4708feb234e059a01bc011181100a64b28a46804f075c2ad4011802218e44a980af0052255c04980a3004e00dc3bc807f0191009e01f80290d56009c201890912ae02bc4a980110c72242c3b880c703de02e201bc93d02de254c21b80270052100c05788db0c7222dc01b807f04561df43bd80c31d3100de014801112a6028c49e816f016e03c2014c13d116e00a43488011015e02fc06d80f10c7200dc3f08779027a08ac49e816f12a629bc3ad8957007900a600880af017e036c0788639006e1f843bc813d045624f40b7895314de1d6c4ab8c0f005200f601e8e9b08121e2a01ecae3180e2bec60a8c0b17062e848648627007900a63bd8779007e00a46b3871b08b9036e09e88b712ae040a05fc93d02de254c09e80110c7201fc07881630db618a406d863900fe03c405f8a9b004e0fac36d8629127a05bc4a980111216308405788db0eb63cc4472844b0f021dfc1ce8d7f2796317468084a71bc9058e31c807f01e21b6c09e8953004e05dc0b183fd23b505de49e8953027a18e403f80f10db618a40b7801101b72b5452c80db116d058e49e816f12a604f4008890b0c7201fc0788629004e1b6c057875b11aa2b840e588db007e3cc4472844b0f021dfc1ce80a901ae4f2c6888a55138a0d643f08e49090a3f94627869125d104f631c80af0ee201fc078813d15aa3cc4225817c827b242c31c8011004e254c0638163015e1dc403f80f10eea1ddc49e816f007e2964710817d08963cc456b8ab502ee0fac09e40c792ae031a09ec6db0c523064300813d09b105f605787750eee1dc446d8027213205dc1f584c527960d820bbc0af0ee2255c05c41638c7202bc3b8807f01e218a449e816f12a61dcc21b80110e1a418c5718ae11b4202fc23a40af92ae02ba09ecc49188a307c5c4888517e502de36d8639160202dc893884f184e31242848e1f20c502de56a8acf14b2346c9719063143102be4a98027002218e449e816f007e02dc0578691014604f4078807f006e359c38d90d30fc24f140b183bb0aae10dc8b18c0f02ee2b545719377193e112c5eb810706c23d5478e417794de037c4a98027002224f40b786391d3627fc19e81fd226e0f641f58f4922ad04f605b8c0f02071b6c31489530022301c74f8c1481b7242c6628c20815f302c4a98c15004e02bc1f583630c7200fc081848507a2037c09e80db01e104f649e816f19f602fc5314103816e303c49e816f109e03d40788639015e036c01340f587263f92057c0b7004e18e490380af0d56100c064807f1c6a2f5c31c893d006e1f842bf8c0b002205bc6078627109e301c57d8ba10a12461401882110dc61b8407a845304aa130c7608717101d03d638f83190e2e081c5cd40c98192302a046c08d075d032607886db00220e52057d207016e00444858639015e03c458086db14e62252057c93d016e18e401b857f015e08ac60583c10c4e040a057cbd70c7200dc3f08011240e24f405b816f181e2e0c6038afb1816213c5f585090c4e00c438580c914362b8c57080af1a7a019a064c0b7181e0044603884f18162bec31c80370fc201fc4a9890b127a05bc43f888d01921d445d040c9807e1fc44fa84cc816f254c60a80270022032405c87e30c72242c4a980c7007e2fb405b40dd950611ac22240b7981624f40648011004e02e484f86391216254c06383c102de189c05b80f1006e14a43f0857f086e33c45eb8ae315c20d6452c89ff1a7a279c8f08d4d23ce019c3b6876b01da257205bc627127a032401380b90fc605bc36d80b70e1a36c41b28b8a8173242c01380110c72254c063893d02de01fc07880b90126028c5bd8bd917c6448c5ee40db86c6240a064c93f004d02fe0138a571a7a13c205cc63900fe03c436d86291216009c0088953018e0ddc49e816f17422e0c6038bd718222bec7db8c15008208b405c40b7927a18e40138011166a242c4a980c702de00fc31486db1b62286c43f80851ce2096c190831b10de15fc0f240a181b643ea014c72302c5009e4a9893d02de) (ReplayFast.packedGroup 6 0x229c0fa442f8576110422288db06e64c7465784ef161d0fde01f868b024a04644118827104a345c46e88e7088a0dbc42f8aef07ee2f942a4807887ef145403c436f80ae41c48b3419195d619ea0bbc5e3232d04960c8817708660dcc1b288db02320aec4ab8125106632342d484ef00ba2c2c2628929007e24045938528824b05dc1b9812509d20fdc4364125832220a40bb837311b63d84092851521ba242c4a9869882ef00fc08c8e6f03220aec59588dd1b2a0dbc22183f70d3a2eb432a8177223e25244ab8b2c87ef064415d9230877b18bc8b8866a86df064415d9231007e04647378b2b04a7027434e865883230464737803f0322094c46d8a6506e5094e59581670891064608c8e6f007e0644129831d96560274224425384a6064408c88db06ca0dcc41d84eb0caa1a948b7902511f9094e0c880f1023200fc36c90710ca60c7402e825305ee21ac42f8aef0882111449488db06ca1cdc812893d107629a44ab8dc102de11fc5de42539cde362441a90f324aa496446d877f013a21420c8c25303220c762f185d7106d064608c825320e206444a592590882362434e837310be2c1432d4253807e196432e86a111a62a8a0c8c03f00ba0644473900704a62c140dbc69d0cb5064608c805d0b02236c3bc877324ce24f40fa411980f600fc08c843b087a06dc595819102ce02740ad8d95063a0dbc1fb83bd126a21ac3828eaf17750ef603d831d077a24f475743f78cb219743508aa2877b0c7403d8119087a00fc21d8b2b0322059c04e815b036e0dbc1de892911ba1de46ca842f0aba05ba1dec85f106e0ef42da8bf90bae19721dec93b1d5d0c7601f81190876064446e87790eb62cac0b380f11b2a37ac04e8431090a01ec598894b06c2127437b831d12aa05bc8fc81b3189d0c763458513111106ce1a89116823301ec01f895707ee2cac3bf8439023212e41b7883b09d613bc85e87390b2504664a4803f07ee2cac21c877f12ae121403d8929023220ec41c887f06de20f44628075036606fc258816f0d3a25ac36c86550a2a146404483bc823324a41fb877f12ae0c7408c848509d616bc217816f0d3a195458586d90b2203c423f8bc30b861c345258fe488ff164401a8953205e303c60a8c0b109e18bc3868f38885f12c4257882e87ef25244ab803f11ce1de418e83f58a5224a20fac1f512510fc634590f8863b00fc1b28b2b063a117c49886f6877b1a743ac431d807e0d94595807b206e3bd48d08931094606ec18e836f077a0aec2179020877b370c41b923f21e50dbe4538e96863b20c46e190f30bae175432e411980f63bc41b4836f097e046418e8dc321e616ac916436f86c235442d886f124921b5c92c82bb064a111c46d91b2823300fc81b811912523bc437486d50b660614473877903eb00d45d3407b827e01ec0fa86e906dd07d603d813f06d625242ad83eb07e20fdc254847f03ea26849248f3e83eb01ec4a4836b027e00fc46e83bd07ea156c1f883f707d612a423f8889201a0f5c0fa816709da2412254c55b07d601ec1fb813f06d212a4898856f204a3c9a2b7c6e916210fd603d803d027d0ef62ad926907ee0fc41f5807b12920dac09f803f11ba1a841fa80570c9a0ef43bb877120da1fec0b3847f0b1612a430343bd80f6156c09f83eb07ee1a841fa8057077a467479343bd8ab60fac1fb813f0d4201ec1fa80570c9a49a41b5803f11ba0da43c181670fde268425483bd105e128c58886532375156e03d8949027e00fc2ad911d0d4224244008a3c8ab704fc03d836b007e1b9a03dc93d00f510563528414853b042c14e407b80f643720e8c78103a114a601a8bbc83df1dc489c407b92ae01ec0f78529181d15566098c0b0e1a3bca294c13f0d3a1f8c8028b6516ed07be4ab80350a522ef409f869d1ffa00fc1f58d8303de3a122a1c70d1c9514a64ab807b181d01fe399807e822f254c47f807880f71e1409f89570d3a05bc0788953182a26a45b2811700f201ec0248be6822f04fc34e895702de302c386884f06d644e48858c13022e42ea09fc13f0a1324a4008814a89ff1f8460044f18b3616545d144d99866207a048c78122f90236048808c899b1a2483644c5922e362415d8702895b0d5c4b244a791da1f52252cf050f49068e80e81a2893723b43bc82511af628fc8a290170196042494c92ac892b0dac88544758f6e1eec3b3854288cb0c2c5b5445d88be0d941d0839d07f2089a21bc3e506c60f3a216c617110e22ea205d2d50cf509063dd876904811026918817790b205da1fec85917590fa61f7836b06e90c9619281bf0c2244c21ddc1ad16d50e5616082bb152244c42d28c3d13350dc640e881f0ed617042f98a990b390d8624c849a805b02a4016419d833a070a181ce7f0ac22c0c3938302867b0344940847117510ce66a08bac8643020c70e431ba192130c033430d8f1a0bbe1bf890e85c72bac85b42b58ffe088405f90c716b509f6076899284f33aa427c425b83b60d6c1d6422d83b6090a0fdc7ff169507963b4896481e303c462b41d186e23f7a0e5c90f159e346c147891c818f0fe406341a98eee2c320bec2150fce47da0bbc6550cb2147c665805c803b0da400e837302ce112458882c122610466379811906e607420bad16304e105c64ab803482c7255c206413f9216437208cc6f30232)) (q (ReplayFast.packedGroup 6 0x2407890df0dd2358c465407b803a00fc34e83d91212203400487e1127a05bc6a481130af60f0201ec0090fc224f40b7828f111602bc0788d0f0c5e3f944548ae306be1d8c4f3401da1ba242c49e816f003a00f41ec807a807b007486e890b127a05bc01e807b95964f9201ec03d003a1a7400487e121ba24f40b7803f07d6100c598857f182a01ec6058ba117061f6c5e889bd182627f44ff8d3d15c6476c57a8b550db203c4385893680f700f4573801d21ba242c49e816f17ce4f9201ec93d0012309201bd0dd121624f401a91f8803b1a7486e91b1259a14a2004c01d001205c486e401d803a4374008895718121a745de890b127a05bc004803f12a622bc9f2401d92ae00246088037181624f40b7807b003a2cc45d08239007a150c078403da1ba00444ab8c09121624f40b78009007a0e12042c1eb05cd01fe5b082ac806f00dc06e8c0f01ba024c00e8037010a251c4948a6f127605bc0048ead022201fc609411181ba002460840dd92aa0212049c085128e1422042c957001200dc49e8932806f255c0428949006e24a2042c03f010a00643ba851d01262f145ae8f7b0ff61fd408840938d16021428e865b16161dd401f8ef522dd021601f91a7010a0dcc345801d01264f2c32c80dd00ae065c16340dd81264f2c1f8805d1156024c9e5868b0cb643ec1b9807b007e0374a0f803f02c634ea06ec68b001200fc4a4840707e9024e3458009007e3594340860d069a148c95c40858d1600245cf809d1bd6133444f400980121dc403d813f01ba0494042895300f22b2c4ab852d0819021600487710109002600480f100f624f40b7801d027e254c01f894921ba1a7409280dd022e4b343f18957230e10340888093052215540f881e90db214741b98415124a157c5428cda822f04fc08b808592ae002449e816f003a04fc4a9808521ba049431c8343177a2bec6098c0f06f62b82004c13f12a600fc4a4893d003a1ba4465803d0b4619a42be88750e3a1dec27480090645049609f801d12920d94494869d02b60494078879921bd056e41e8a6f0ee21f8c2674125927a05bc09f89571292254c00e80850d3a24a41bb8417024a07e45708d3d23f61b7436f815b0ee21f8c8c384cf13c21ea42928879121e0b3c57d8b1a82b700744a4895712a624f40b7812503f22b9455a8929010a2b848fd86df0dba34f41bb80dd082e304c6078df517422bec60a90611635052e4f18cde824b24f40b7813f12ae1ebc385870d2162255c605813f12a601ec06e8a0d007e205c2c98a1700f1037609f80dd0d3a434a06ec957027e252406e812511fe39fc2b087e90e723aca092c13f0d161fc4085801d00f6012c4a98079102e1dc44a6817b02ee047443c40dd929204fc085807b05a61fc400e8b31127a1a744a9816f010a052c1a18ae313fe03743b892cd02f6012c59f8805023a08bc09240dd80f624f40b7801d027e254c042814b06862b845538d3d01e21a744a4892902162cc453788e5121e1b6422580dd0eb6236c32c902510a2302c2238485054606cc40e8bca81bb01ec49e816f003a04fc4a9808502960d0c5708d3d129224a4537890f0896239436c8ae31b4227fc078869d02160b4c3f88b31007e196432a9025181618bc386815b242203742748b27063a0d2a0adc07500e60c8c3808531045e19c419a80e9230103763f8803f02b601dc06e415b86e624f403d84bf0885052e09f801d007a0a12092d15f0669007686e8011003a052a08cc4e712c9043e0f892cf088900760928119007e40dc00e810f06e60614473809d02c21de441688a70882056c4a4923108c216040fa415b807e40dc08782530039043e00e8119007e2cac3bf843f021e20e4275815b20e2408a0adc01d007e2cac21f877f021e20e427583650d3a093432d410f803a00fc595843f02b6049443f8119107a043c838886b031a255c49486d9127a3c9c0b7818f23f5063608c801d007e2cac21f810f20e20d940ad812510fe02a48b7865312ae232c0c6410f807e2cac1b2801d021e197432a8187120d043e01f8b2b06ca14740db886b10be1a7432c80a922de255c494815b024a21fc49e816f1816043c1b49315226222942ae41b7803a10fc08c869d06dd007601f8125023210e45958365003a209c22282f717ea32e40db85190a3a231443e41b78cba19540c98906803b00fc08c812508722cac00e8287036e1464219805c850f00fc08c8125087200745958365049b02a48b7803f1656056c092887f084e255c0c6cc0b021f03c449e816f0e1a34fc4ab90dd06ca0d3c03d8b31177a00d40858b771742303c1ed8e7c803b00fc08c812508721dfc81b815b10fe01ec598824d03260654067818d088a007408782c1050e194449e816f063a44c40e0870b12ae24745718c0b179e2e0a19ac3b1066a302a18ec6110c0a1d62126c69d0c9d056e092811900f600fc81b831d049a056c21c424d8d162c2c02b80590a2a1474274941b04990c761fb803f206e049408c831d00ba0fc4218843508730dcc54e88e6886b0c7402e8519246242f2218c09d16561dfc2d4894e863b0fdc01f90370d16046415d84310caa3acc18e843391b60dcc275931c886300fc08c868b07ee10c44d088db06e64c7427787390cf510c601f81190d160fdc217846108da119c81b8125086a2cac6ca81ed02c2) (ReplayFast.packedGroup 6 0x16042d8c49d0b5f12bc19240cf900a033c58b45ad88c2118c40245ab8d2622622d3c4490649168e4a8803e814345e4050459b893a20ca2c9c49f20c90b264a882c920c9027637e9065259a027477882c98db206340b781630bee0544779870d093d06a636c9064813b272c3ff8523210e1b643e088db099a09740d48775013a1a244d193d30a6215349e5867f0e160b242c981a9099a1ffc3e0877527961c942fb45938e7624745718ae11c4234f42c98c77169a31ba2c9c747273a112c1b0844285931a244d181a9099a1ffc3e08775279619fc38589cb0a46421c36c85930e7624741648ae08b2706a426687ff0f821dd49e58725183500ae015906287a323c470b91bd07a1162e11083e7274516160b384d08b071dec2ab84f48b03128c253805c8aff094480b457d81ae3c743aa457b82ca12c426845798e1a05422bacb21024915ce4ac803e8ae30f74092456f8e1613422b1c03f12b213bc86c418f873a0e84110818e88fb0b4c26885d708f9157e11c92528abb0a8c3a9407f860e01fa2adc7710fce3c322aacce711e239cc20945438b220c92042cdc31e9a02121f0c3e1024914b6192932101e114a63be93ac89df0634420816e830b1a1c33d81851fd613bc06a9230827b1b6c314813c8a271e943d587ff157d1426477877d04ae17e2280c8bd0b922302199c6bb066504d62ab81348017234400542e5892e0b9200ec689003901e6048807889db23b439e44eb91b230121f8c8ed07e10f2647683c881ab015c06a40158d6200520b5c6b102d503c636a80f089a31b44078416782ce03c20fbc1f701e1133e2d680f089971bc407844c58dea03c225fc6cb01e105660ac80f082bf057c078416582ca03c225cc5a701e112de39680f089631c8407844af8e3a03c2254c71b01e1129e37780f089471bac078449f8dd203c224ec5b101e111fe39480f088db16cc07844498b5603c221fc77b11da00642ab908c887b1b6c4314235891e08d209ac77f02690a7e265829e8877423c28042e587de0b9221cc77d0c1d10d636d8fd4803b1d7400e443388a6260213ec0ef04f910c64778708884f180c2ba43c591de0f120bfc69b02fd10564769188882723c4300402180422d22208cd6d115110361fc90b2804b009459c402380462d9a203c05b16d1100e0128b4e87ff127c6e843e9947e0fa21fbc6a30ae10fd63f9857887e70f9c49643f18ef64ab2170c02305c1091e039824687d70f9449542378d4608da1a3c68f068d0f6e46d903287931de46bd43c78d36287a1e0c7ff20910ece1fc902a87631a7c88c43958fce0f221c2c49917f90dbe3bc894086d31de439542e787e60b9a15ac3ff05690d7e1618394869f219c25b434d8eee0eca1a5c77d10110d0e4768cd4866b1dc4774426f8a2e09ba173c10105cd0c9636780f0863b1b4c07842e791e209446eb83cd11b6032c2ab92ad064a1a12169c6d701e10b1e3ba8777020d0ab63bc84a6853b2cdc00d8ae0801300247ff40db8012036a148c0090c490a1e00488e2850b0024440426d80122bfa129c0090ead025e0048096849b002481d422b801238aa114c00904d907e60048f2c83eb002478441f1801239da0f5c00913dd07a60048fa6836f002491341b380124b0a0cbc00926a9063e0048412831b002463a417b801210420b8c00917d105be0048c7a82c70024640415b801230a20a8c009189504fe00486ae826f002461d412580122e5208bc00911e5044e004881082230024636410b8012318a06ec009102502be10993f0804f009c3ea40a7a1f61a12051c0091c4209b2049c35709e101ee1b98bee80f320d41ca883280e308bc0e8403f8012305a01ec00912b500de0048a61189500d6852891c8013255c004401da2c63b442a485631a0500469e285632601002686e80111812254c34e80090fc2437449e816f007e007401a803d006e3ff45ae8b310afe3ad41698c0b1f8a1a545de4037803a00d401e869d001224f401b829d1c6a1fc4598857f1d6a0f6460580790aa2200c43f8922807b1a7486e890b127a00fc8698ac9115e01e46274035a1ba242c49e816f0d3a00fc00e8035115e434c9f24035803a1a7449e816f21ba00243f08035006e0a7471a810b166215fc75a83d9007a042c34e803f21be1ba411590250ede3eac0194035803a1a7449e816f21ba00243f0803f1ffa2d74598857f1d6a0b4c01a803d81e23f945718ae113fe1a546638b7c806b1a7400490df0dd2232c09b8151078d007660a801d006a03c200ecba1182a00f400e869d127a05bc00487e121be3f2c0388c0b00be2ef45e28677200a09745c187cf16622f446094071807e1a747e58909119614943748feb21be0024051871b1bf6192c82184d1014e446a01ac01d180e00f434e80090fc224f40b7803f00e2302c05180350afe0f043ed805f0fc61dc440b887b25b62ef201ac69d21ba01ec5de80350fc61dc444c822880f71a7401f8363200a0fac601407197421e1400487e1007e1c343178d49178a2e0c89191a31f0e360c598403d803a24f40b790dd00121f8403c807b182a302c57d8c071742303c2ae884f1a9208440898b830082024c386862f23462cc41f5803d06c6257c2428ad313b202a406f8272807b00243f0893d02de18bc018870d00e2343c29a80e301ce22a4459803d130a0d7c8f940938d3a))))) (q (q (q (ReplayFast.packedGroup 6 0x141c27e8443009e1b941ee4443898635b412a8459121e2b5474d89f30f1a0e2c3b180b19ada130c12980b104a90f7641e8163121a2b544f982cf08ae02041c580a910c10c365468acf0a662434487837f0f263ee42838a7084df058c1a8816f1ada06fc36e86df04de2a345678533121e09541bf830d0f1a03b44f8430d84be3db4446888b11661244687426f9a36367c56641bf8e1a18bc40a816302de24348fd8b251e722b3c43f888d11161d842c88d1b15e63b042dd8bc082ef05dc43e41939bee25820acc03f128a0a4406d803f07b225440ac81b6805315946b686270c5a18ac0a88aad022216dc2f58a8f154e47443c68483040600a46194099828602620beca8f1a7a0c320accaad008e075435490a9221a460c0de815917ea458404041598fe61d6414f862322c221f2060c15f186e0664060813b88da03c207dc0471e2a34740be93cb0a9609ba050c697008e03e407d8141226202840c9904a81b700fc4ac85a302c63bc40b785f702e22c7c1ee812501b620f4148803f07b2075409d91310676062457081bf09aa1214732815915de06320dfc3d9007e20f458f85a31de2058c0b883dd024a075406d813b22620a4419d818915c205bc2fb82f7037e13fc240848902b106fe77885a30bee20f40b1844b121e2b645678ad517ea0f6401f8b1f02e20f7409281d501b604ec89882910676062457082fb02de0d44231925915de17742ec818d1cca38441d484910e161d6434f8693012e04dc0a88d5713ce3eb4140876d063a094c0a180b51321062669e801b121e13fc225849909a90566490891f0e1621fc44281110fce16d4855824f02a2011c3ec870d21b6129c192413b82e22c7c1ee8125007e07542d181631de205bc2fb835101b620f41488265033606fc09d844b121e2b5456789ff1a3605644328aef24b2062427f84890f9224848648f8b1ab61c2c27c81c1139e037c80e83b482b33bc42d185f7107a058c09d844b121e2b3c68d82f717ea05c458f83dd024a00fc0ea816f031a21e470885dd0bb21c2c3ac869f0d26183409b413b807e0a440b880db163e0f740928ef10bee05bc2d18163037e075441e83d922c204ec577805d031a48642ee85e102b22b8469e81b30af6449c8a7813682b33e4470884ff0e1615ec3ac8a930d26054209dc03f07b205c458f83dd024a075414880db1de217dc0b785a302c606fc26a8073107a2cfc13d8ae102b21a4c57580fb1eaa04ea0acc15102b2327c83184ff094e15ea13dc171163e0f74092803f03aa34f400d890d09fe1b640ab857b0ff2449c09b415982da066c6b68885111a222c08888b302b22b8469e801b1aea243427f825f0db21b742bd41598fce21fc0a8877302b2122448d84ff02ae288c221807b11b22c9c7ad854b270609ec3d4415992423f9438584a702b213420dfc19b06a220f42428361037e13fc00d8451231e4b243e48ae10e3e2b54732891f1ab643247c589f3031a21fc1cc88b302222bbc4dd89df0b6a05b4028815107161c347cf40fb81fe03e634b8d1c8113177404440db807e251407d4077808e01dc556854d0d2e044407c8f150b1a3d041948eeb0c2a17fc45f831d01b62ac214ac0470ffe18843548f151e823bea07dc5f70ae605c4148803f07b205bc58f835107ba04940ea80fb10e22bbc0b1818d051e180445681110be604dc14a860f00ba486430f85d90eb2184c04b85312395183e3b2883d00b60d042e4896b02621b6436d85428be72bbc147887102c607540b7883d0d3e20140bb83410be61e742e486550db225aa2f9c11103aa016c1a08b9d0b9217cc117870b12dd18062fb857315de0a3c0c6887102c600fc0b88b1f07ba04940ea835102de01dc03a883d05220f643f3860f00b60d045ce82f70b9208bc12584d5123e25ac2608ae315c21b644ff8d3d076a3be422c874b0db20a443f38171163e0f740928d6d0bee04dc14a86db0dc218040a885ab0b09183e577818d10e2058c2b9803f02e22c7c1ee812503aa05bc2fb805d2432187c2ec85e1229e04dc14a87590d2618360b7815105020c92300c62706a203b41d4891f15c62b847d68d3d09a625742facd7504a9175e31383511c223bcc5718ae10dc636847d68d3d09a63ea46ba80ed17450a063868280852b1c2c25782818db63bca07dc03f02e22c7c1ee812503aa15cc0b785f700ea20f414883d900b2015c2fa832912a221e40b1877301f60544140910d0d3e1aa404b813702b60a2c08888a30c020ea42d9870d19f604f4531428b9ada448c54584a7095e12742eb42818652011c14a828b050218340888885117a2abc68d8c9b0b6518363b988a30fb2262450146078e1a18bc29e86cc81f700fc148895102c605c458f83dd024a07541a885f70bce1a4c39180fb02222214303848f092216cc06781370c52449c36d8ad5164a29643b487671fae094a303c91f12d62b9436c8ab50eb2185445f40fb8fce156407d45f5807e254402c80570ae605bc41e887902c60f6401f817100b22c7c1ee812503aa17dc2e482910bea1802302c989026d18060a880570c01180e24e83248c0305c458f83dd024a16cc4c480f5026d17d634987230be6228c2da45f383aa0444442891f1fce25aa2ebc31d02be13fa2e4c4850912135492c84fe8b8701740af84d08b6b1f9c349834311da3d6c12585ce8b67) (q (ReplayFast.packedGroup 6 0x1812031c163163e17dc00f8ae1003613fc5728ab5154e2b8c4ff86d902ee00fc0ea808102e20a441ec86150c2e186405b80db0db604dc34f90cf0eb2018c2b185711311018e385869f1ada0bd44dd8261003629340ea835104ca22f4194897f0312018c24782ff15d60ed40a880df0c5e03b488b927b029e031436381d90231036e6b680551492058c0b88b1f06a202040bb829104ca00fc1ec853912fa06342b18fad14fa16744bf82fd103d02de13284590dbe036c05b401f8db205dc01f81d502c62c7c6b6808102e20a441ec914b123a247c64f870b090a13fc0be801f0c2a0c543ac825f0d3e1b8c09b401f890a05f46b6811504ca056400f417d83aa16ec3709259026e45844c4415988b21b7c76480db8a72158a00fc97f089a097c4608979003d01960278177007e07542fb816302b605bc0b88b1f06a235b4040829104ca042c0db884f00ca3b2445d838106fe115c22c8ab315622abc55a8e9b01b605f468d8fb91fde141c4678763123a247c53882610d6e0ea44c3896480cb058c42786d902b635b430a86170c32019405b845908a2097c27f831515c62b840ac8da102fa07d40f88567049a1a7c2e3800d0eb23bf45758150862b452c48e8423123d02de4878ecb159e346c8a5891f0666124405b406582c6213c22b8d7504162b3c18c8d1b03ea247434f8f18809f17dc0b1815b02de05c458f83511ada05dc14882650b36185c30c80650216213c486896b15aa2b5c24784911d3627cc55a8069098622f44f6832f009e0b3c22b82d90b720e2c27b81f501521a7c4e9406582de17dc2da86190c2e058c0b88b1f06a235b40408177052200fc1ec8315123a3bcc1158ae315c2063422b84591c422934032826100aa3b7c5d58a49134e0e3a18ac16f0bee16d430c86170c2a05c458f81630cea13fc0bb803f03aa35b4040829107b21c2c386871302a21a4c3ac84ed0ae248c409b8065074e173c54d8a9f1a7a2b946ba8a8122960c5448f43a7874e08fc4b5916d1166215c22c825e8b9f18a4385861906a21eec29886730cfa295452c80df1a3632a456a83b5229635d4540844c80cb1e1408887e700c913b60b1816f02ee05c414883d9031a158c730896b15aa2b5c1d38e21156a08a445e87e709da0ca414c45b58c2e05c458f81630cea13fc0bb803f03aa0204148826507b214e40c685631cc23bcc4b58ad70e16123c2488ab5155601a44f68a7d06520cbc2e482d10946150c40f45ab919e206a2cdc171163e058c2fb8177007e05bc040829107b2025214cc21504960a62032c11102c619d427f83511ada205429c800d03a213b448e822b23f62b8c570845708b2215452682f500aa26ec03241d1842a092c0e8406594920444276823b02a218bc35f86c113ce139c2cf899d00ca1636001814e84771a4c575823a89db1c2c38681510d2608ee2d588ed0b9d025633a84ff03aa35b408a826512da158c427810b0a7215c404a823b15c22b9469e8ab5215e244211dd14b123a1c4c38884ec812b25b42b1884f02161dcc33a84ff1082215c42a83511ada12141b0891f22da179c5718ae115ca11644ff8e21149a2ad412f82f504c2015446089a5137629244bf82ff00c60ed46d982c30b1a20cc451811104762eac4d389650b3e0254362458d8b2230f4045814f01e61b1433286c28ae30d0423082bb248114e63b981d509fa0d8429c846122c114e60ea858108ee112492c80c100b911de23b913109620c9227ec49d01aa16ca276c96d10ae215403488b313da097c197845910ee2302200c00d0ef20244419849d08da11241b0913124b201ea1e3c88d08010cee3bc88a30b3503ee0ea86a901f50c9e88681bd03760f1c02e829f22c105360d388b316da053435e898513cd003e575800e861b0a5405040238f161e4c3b182df0045020601f817712b20202177c5390cdd05de0b88571163d036e54780da82b32b8c5708e9b01b734f4177879281131c8c2ac93c4810300fc4a88177119e0c3477885f701b605640b78b1f021620f40b88291007e0f640b18875036e05f457081d50d2613f451080890b1a13dc1938bf50102178c24f9161068217241b0892109fe1af4964432794421a4c0ea89130eb2197c898870b0676093c49084ed090a0c9c062458d919e1e2c6488cc90db22b5c489930d121e44c427f844b06760d8426a44fd861a1a4c01f81d5119e036c0ac816f021604dc0fa8629192212a436c8759064a17fc0444177861a3bc42fb80db02b22c7c0858171052200fc1ec817689031634898417782de07543498939102a25440b181b7090204dc51084fd02ed163692f836889fb20f4167805b06820bdc26a85c906c213fc00d8451261a4b243e48ae10e3e2b548a58d5b034e165c5b082ae8903056c0b78163036e3a7c47686d90db612a433d87590ab202221c1c3831f71110e07780ed04a50f7630b888b1c9e23e2186c03f1de217dc148826502e2036c0858b1f02b205444a8815b06a205bc6b6883d02c621d40db82670ef209bc1868d1b1952367c76088f92296130c27c88b313d2273c1ee837f0406082c487824306662b54765844313ce18c431982528887233c4c280ed076a246c33543dd82de23e426189e91166058c0ad8d6d107a0f7418c879308ae1164547833304be2ac430c88c287bb130c53a816302b620f427b81f503e2) (ReplayFast.packedGroup 6 0xc94268911b269907b6476877903da2374008c5570021007646c801c890726143c540fb880a03ea232c4650c8d120600081e3235511962dc80b513e1017e1d2870d14a23f94187848516d6451402f427b9c2209ec241444d91ee0fd495587e90cb110f64768a210d0e39fc030440b8f222982079c961134a22cc07980b88803158c7c0818c83cb2eac0f28a6c87ef1de45f6439f889e4f2c203875485130d8c1f382888187458c061839e879f1d7c42482070f190f0634787e50aa21dc443d42c791e212a48ad82c70cfd0ea62e2879a871f188c290838e874f06b4232438b895219ea165c2cb07162294575438b85961e1c86b42cb8ef21544165838a84871de447787f304a203642fc41e383c6090a18cc13702a2189c18c431f8a020c7a1c7c4490bc90e2e5758c9c870323b4205413b8276032a1bfc15f00b90db653d891c864f12c4898431f8f36230218cd14902490a7e7088e65110617ec0d6829e862f0d54256430992ce265a0d9c46d03650bfe00284df13610bf647693c50cfe155c29490fa85df1dfc2d4883285b3092c3ec40f18cba424c078429f80fe33a214ac8ed17650a462ed87348507133c2d7427b8e16150a124c0d1049109be19c805c844b0d8c10982248493147c32b423d84920db2112c2491d9a0f4c14b81bb062e12f20fdc71505dd07c612b836c837328ec9d441b38a2a098a086c01906e6125c4778257079e0f5c1f7810c823b034c19a87e71a4e149428e805d00da092c08e4195a2c649840364189965e14b41d1417d844208945ed417781e20c940dc8e8c82331b6c6c040f980f2328a050ca3b11620c7c3a9400d88be0cec006836122620594724401f807e256400f408188da1dfc41940778efa39d2023c01b2401007e00f8ef10bed00a60fd809c803f168c00f8177052200fc1ec891900ee06dc01481370d460fdc55687f3008e075419390a8805305dc148801f0b46246403b81b7155a0544040824d02160a3c2b1818d02c605bc0238171163e0d4401f83d900520a044f38b2515aa1b640ea86a9036615ec886407781020a3c2b1818d0b46058c0b781770522007c0b8803f07b2027409b87ff0782011c58f8d6d00ee0544140862703aa1aa407d8581221a0444545857b09fd01de58f83510d2e075478a8077032a036a03bc077014102062d1816302ee0a4400f8047010200fc1ec80f90e16046436c817d0ffe1dcc6be81370db614e40ea86a921523eec268417d82321b6407c870b0b4624640bb8291003e00fc0db8aad02a21c3485492f909a1046607c870b0b46058c0b78919003e2c7c6b6817702e20a44132803f07b2046408581b7109e2ab44868151159e1c3438a871703aa1aa48548d1b1e2a037c97c914b015222cc27c89cf02fa04dc24f84d082fb26e44868ad513fe27cc52c8acf06a2189c5928649130a3b943c4898f23fe0e2c0b98152823303e42d1801f010205dc0b88291007e0f643ff87731afa04dc07d878502c605bc2b28b1f1ada0f6408888850cea13fc08c87730ffe35f41e0804703aa1aa44ed853900ba326c14a80a102a104661a88ae315c2388469e8d7519a234ac488825504c20e045178a2b02b21384467898d047a1ef207cc5a302c605bc48c801f02e22c7c1a88d6d010205dc148803f07b203e45568697036e04440fd8885026e24745718ae114b234f400d8d7519a234ac12a89b7148604620acca5913ce380c324411989fe293440a85390c521b6c5d5843d0c8903e62d1816302de24640bb8291003e011c0b8803f07b205440ea86a9215244340dd81bd01f21b643ac86230232042c0db884f0fe60a7c8b0805d07ee09ec09b8ae10db62cdc06084fe8233007c0bb86a90b46058c0b78b1f1ada02040b88291007e0f6407d81fb022204dc31386db151614e427f40f9803e05dc3548291008e0f6401f81d5221a01d42d1816302de2c7c040817101f2213c08587ff01f6044488288850c2a025207cc1510b46058c0b7801f02e22c7c1a8808102ee0a4401f83d9121a47ec567887f110a346c0888b3701f61de427f810b037e1002014c16f0c5200a206dc697008e473c07c401f807e254400f40b78676112491580f1064a06e4240408985764c741b084bf108d019624e8360803f3bc400f40279dbe009c3b38964804f3b7c3db87b5047e14da00fc16302de05c458f83511ada02040bb8291007e17dc0ea801f10fe0a3c442888d11160444031810b109e009c03280b70cc21a4c04480db09fe122400d8451261a4b24570871f029a2b5206dc693001a003a05bc06502c61de40b7884f10660f640a890db04de1f7c2008449050620d427f85c905461f22032c16302de213c3bc88ed106a05441518064804f058c3bc816f109e20cc03188350546009c476815100cb09bc2008064804f1de41b780270fae092c11d40978d26003a032c4ff09121f22031c7790fce20cc03193b3009e156c91840638ef21e92027c69f0cb2156c4b9401f809e1b640bb803f03aa17dc0b1815b02de05c458f83511ada020414883d900ca007c22b8d7510ae3b2c56a8acf1d920b644f98da11a36185418a838b123a247c64f870b075213fc3ac869f012e1a4c09b89e702a21b6c05a83090a7225843b6818c803f05dc01f85f702c62c7c040829107b2007c5708ae500362ad427f80631176158c29c85710db6))) (q (q (ReplayFast.packedGroup 6 0x1d9412d8a9b15c23a5444b815684b734f4553890d10361b642a1422d8a021602104c01b15c227f41a98489008e37347808b6c840712a425641e7909644b412a41ad87da125c08782331d4600ba0c8c4c500b9058e26284cb00b9055e7f98edd074e2f7a06cc69b1d160fb42a383f501b2113427f8e2d02a21d6c24f8353090a445a000c001007d04160c88497021e154c76c40e3888a409458140018bee2c7c08590a71ada002c31c810502a200042b1818d07560dec5588ae112b205bc1478a931c2223e445e849f0e2e21cc26189e9066639a454680b1954a09ea056c4971c79000608281510bee2c7c08590a71ada002c31c895902de06dc42787790756000409d862f035a01341048b6308b202b40b88351046a17f40df87630ec21b7412f825500aa058c4f88a2d15c603b474d89f313fe3b1c1c483af07ba124405840ada14e042c0b7884f035a01341048b630896105c3bc8d6d092e0dac364844102860aec189835f1f1e049405685bb087601740ab828c815b213c5b184590c5e0eac12f825504c2079c70489f101c602b44fb838883cf18bc386884f11a20c5c3c68a8d151e346c6cf8a25156223e47f2830f06fa0bfc8f741ada14e042c0b7884f07561de41338d6d04ca3a2c0b88351037e1b7436f825f139a058c5718ae51d3627fc55a822c82c7418c76083c682771de424f857b0b620a3489883610e320b041b44001a14e042c58f85f7020a25640b7884f0756099c0db881502a235b400584ff032e0d4c986801b08a2000456a8acf13fa2b845b18e9b142223e48648203027605c4021862f1fca279c4c1898513be470a021c49f0b62010a09dcdcd02c5010e51f80430b7245142bf91dd027504162fb8b1f0216429c6b6800b0c7204142b1818d07560dec5588ae112b205bc0db828f1c22399445e8b190e1617b40d68301084639fc261815b13d2210c199825f041211645b1410580161a1c2fb8b1f0216429c6b685c5075625640b781b714420cec12d841706c20414026820916c6112c464849502e20d4411a81e708b2243456a8ad7159e3a6c4f989ff156a346c512878d1f320e246e688cf06fa26e412f85bf1af1079e20b833b102a1a1c36c86dd0dbe0bac12a826113c60ac40f389f10116226442c80dc83cf0d44104878d0bfa2a5c4d3823103cd04160058a210d0e168c0828aeb0fe64f143e2827884b723b40b785f7163e429c27f8197261a126c567825b02e10cee343849f09520cec28a90948b8b042c853884f12b205ba116c9eb045a22f4777832e845b22341e3822d09220eb21b4c36908da239a2d1c24f114a12641608cf48793224c78b84c2821f0dac4788d6b07fe46f203dc77911da1b2408787df07920fc4949836100f506fe2d181be8b73168c5b842878b460a1a142c5a3050905162d181448b6b168c8df45af8b461a62115c5a3045515ae2d188688a67168c64344e18b462cfa0dbc5a3036d11962d192f28877168c57943838b4621e201ec5a300790dbe76e896f15c2258c77042fd893e0cec270846d08920b0417e433b893e0c9217ec37316f106d642d890f05be1e320c8c68711e20dac1ff819080870cec51f91450afe04ec02181b505190b0e18a88c084f3168c24d800b0ef21a640f692b905f90416476889906de0dcc57591310cfe041416192fc84b732a468d84891a6a2482105ca210aa220aa0e0c33b0c7d058e24491ab1ab6096c13c406b820a0702012c1810f1a37bc16f897c8017168c2b9800b1de206da005c00b007e251401f85a30bee007c08581630ae605bc4278137163e009456a8acf1d36296421d806b119e189c3c5820b02a101ae09b810b00d6056c0fa83828877168c00f8b1f02c601340cb8af106d6442c0c6400b9de2002a035ce8b07ea13fc3ad8f44801700fc08581370ae605bc00589fd15622b84035420b8a8e07d2035c5a30bee058c4278b1f1ada01ac0b883511b9a452c05e837d08ca2b5474d8a590416097c21d862d13c9082e22b820b0f6111962998d2b04bd0df645983c70bde2c62035c5a302c62c7c4278d6d004a2b5452c89f308ca13fc0fc8cff015202ec092837d0ad601ac70a815088cb3a6c2d7437d8dc61b844f98a591d36213c67f8e570ad618f4232837c804b168c0b1884f261a243c27f844b092e0dac2d7849508822a340c682a3154a381a005c5a30216058c2b9816f026e2c7c6b68d3d1a56213c4868cd1151e174c6b48a57004a002c23245af8b46058c7458495009a2bc40c641e58c5207922cdc3c71179160e93d806b01be0ebc0b8456786a60d4427f8e3702e107ce37081f2817b116437180bd20dd0eae22b820b16c500965478a571a7a0eac536853319a20d5c012878f0c8d0b8e0808b5f05c5010e04080428abb12a433f4537864a11b42c2452988da160a28ac4a9193913c6705878d1e560d2a1dec765212e13c440d405f95c2017a0e7c10b026e07d49ed41418e1a0ef2066c3fb039e03340a044b78a3a07da019c77900661fcc2a888ed096e0d12283ca3f07a114063b98089093a03521baca3f06e90fde3e98de686b323b41fb434b9cca220c242855d19d10a7e3cb8f0e8403080414f41a39f1646ac7a483590912068a019c34b11da3f3c019844f020a13b623682d289c3180c26881652261076e27c81db1d51137e236813509e912fe22782d2895b) (ReplayFast.packedGroup 6 0x1c4438981f9073213e445989c312f60fd40e1804515aa2b3c4d7851101c2046a0fcc23f091e3c820f2c069116627b41fa832f15ae2ad418f40f38ffe043c24b83470a2e3b6206dc4a90b02169c2e1402784ca033c3308035026e17dc2b9816f022222140db8b1f214e045417180db0ace05c40ad802709520e34277818d0eca16dc12d89fd15362b844488dcd06d9009e85380bd0bee22146b686290db606a43888713004e2b8c57089f313fe38844f38d3d17563b7c695912701e60b844104027910a452c27c88b307ea2b5452c8e211fae009a0d4d0a70db618a405e85f7110a35b448e822b01262b8c570845710aa27cc4f3826105c220840f240cf806a04dc2fb857302de04444428b1f214e065c27f801b008e2b840b8891d123e0b8c1f6870b090a049401780bb070607e436c86db09de028e2368324806b17dc2b9816f022222140db90a7014605440678071009a03140d484ef031a0b243b2815b1b2e448c01a8a9b0e16096a0d4c125019e17dc2b9816f0222221458f81a902b627ec891803502e21c2c24b82fc8353049406781110ae606dc2fb816f163e164c64d870d15c62b844ff8d3d035209ec0b841a98ae606dc29187730bee05bc088888503521112062c57302de04440268151110a2c7c6b690a70756326c317870d15c62b847108d3d149a2a9c6ba8a810406056c06284ef031a42fc1ab83bc8407326c5718e21110a14f430387bb01be08bc11c88cd02e103163b982370a462bbc28988391b661eac2c883610d8e050c14983d480e305440678573036e17dc0b78111110a2c7c853802902b601c4891849f006a1c2c19284d10b22057c81284b50cba0634292829700b901c608881510bee22141018171022e0d44038818d0eca46e424f91a70e9501c634f853d110a0e3414b8c9b0c0e48c457180df219e388493d80c50f76085403842038d3e221485384970406063476285ad1c423e3c5598cdc84070a5c4c440cf8bee15cc0b78111110a06dc58f90a7032e13fc13280290036011c0ad8a9b15c214f46cb830d219223e412040a38ae606dc08885f702de2c7c6b690a70d0e018420b85ad070a01340678203043e13bc0c6844706a208e420180a31285111e2b9816f214e17dc0db811100c21a1c2d68385009a033c10f84ef031a16dc1018125082e22140b888f115ba125c223815b0082119436c8e611de625ac56a871316d6275c44d44658d0e16b458190250d91111e34384cd1fe22b7c812923119b244c210fc6870ae605bc4428b1f07c2087c0b8923106a208e442683a6819f15cc0b78111070a01340db868700c216b433085f7110a2c7c85385671c6e033c0b88239046a3c842428491074e13bc0c680a30b6e25bc35a8a7a870b018420b8573036e17dc0b78111110a2c7c6b690a7005204140ad817106a2049c101838509de06343b285b7080639848fd896b164a2b54389848f0c6e388401384f888071d9444286d90dbe1b7458180a915fa115c12a89dd06de1acc4f386b4870b1a1c2d6821f24620a5e4338570843f1a1c5818feb204a0dcc61b844719960aec4024127820a05c434385ad03aa101406784030682087c1c2848506c22bac48f8f2115c608bc4ff82970b06049c6d3867d1f26154c06240618d0e15cc0db85f702de04444428b1f214e065c27f80290036011c5708171123a247c17183ed11e21c2c242867b005e154c28e80610cb501ee8fa807a88c7118c92c8cb715de14945764445a14e08ac486844b107a144c05643ef95aa388423a438386a61faa161c48d2011081622b82048567131c550429987de23bc0ea8d4f07d20b9445a925904ae128c1418d6e8497210c53841af8fce1dc4477825110ba0e546448f65202e436c806921309620b4a027c1a10d3e1dc402741a183a21d2c91888670ab5051620287e7093e1d2c14c8341131104e63f387710ae623bc745825116820e546448faf1eca06bc274828d226205142328af8809f1d2c32a804f049608547c98525070501ce0d09172802b452c8a382c2801f1a4c0ea88ed259a288406785ad01060d840078057056601cc222801502d637ac09c44db895215cc24f843d160512b655b8b1c867723c4347833b0cf512ae478868f06760e2a16ec2dd06662302226c4a9216d10ee2368f60885f22cc195831e88071a1c0ea840522c2033a044c461011223242c243f59aea34ac668825e87c31dcc8ad42c78af616c489842038d0e127c83282c704050ede34f81d50b5a0b921d5c69f03aa3bc424f85ad0e960b9408b91a6874f015c15d8867076e10ba1c9c39909f2270c4bd819d227500a634d802884071a1c24f8202871b10140ea853910ce2bbc2c084630181036e20281d501b50c3638b848d1241036e3ff830d01b50dfe519847486f71d2484242c384be25fc161420f88ae083a1b4c6db176e2432119c37f04650d7e1f08b1e85af1dd429684d12796182451f91288027110416b925902ca004c0b3435588aa402a19dc5490a9a28fc76c43138a923c2a187cef719f50c06255901481270e4c48e4009a14e3c8c52a8aa50c5204446b6818d0ac600243b28133138a206c22b845906aa024a102c20507190bfe268832502be3912158c5210a2e496411980ad02be2d4c0b3427b86a2157a13cc6270eca295c55390bf1a8e378c40d835506ae172c26d840284cf)) (q (ReplayFast.packedGroup 6 0x496402e83730b0a0adc10c8f93088208bc426414583aa1a7c3ac40c19c223bcc0438ae115ca0cb469e8ab504963be205cc03502a2008400085730bee005c1478027082e063485384ef02de2c7c6b68e8b02e20d4406081370c4e02f405c815b0062048c38b813b2296123c5718ae112d627fc6d08fad1a7a134c3708d7516b104ee31383511ada429c45989b907ea054c56a8adb1f5a279c3b68443032502e68538351026e02f413281511ada159407d8125017603a457e845702461c5c38a813b15c626bc4ff80b9072504ee6b690a722960792091cef30dc2175a060ce8b0fce1dc431c92cd028a127c060870b064a0bfc86d860b099e0b642c240c1824a05c42b9828f031a429c277816f163e35b47088ef303962b8c57084571b422a9c53880370b8216aa01ac021000215cc2fb8017051e009c20b818d214e13bc0b78b1f1ada19842548035009a03041a88235024604dc05e813b02ae2b845728d3d154e096c55a8d751a5639841b8876d117a0bac0a541579cca124453d85ef0bf63b244b68ab108ae1b84553825b05d60dc43b68ed482773844779808715c21b64370832d154e096c19282eb0eda16444f18cea824723b424f868709b6469c1bd40c183de05c2022ce111de6021c57186e30dc20cb44d7825f2186048a01ac4a911da1dc43f38e8b006a01d473d81d7059a059c16940358fce23b43b883230aae11f40b281672262085412340278ae617dc58f90a7032e13fc0238171156e21740d781d50271005e0008021004e04ec08d8017038208b42bd4017823649644338aef0b02074c0af81990182005a013c02702a2000401087af0ae617dc0b78b1f214e065c27f826506a6006c4fe8ae1061a432447c8069073227444dd803502e20a747a48481034619949c0403596820e5412881af1f5e0a32013c001004215cc2fb8b1f214e1984044819709fe2adc1048170804315cc2fb816f163e35b485381b70222221401a8137004e0544313804509fe008464d82810e1a1b6c570818d012608ac5268773107a215442b84590d7e019412a859102e2290c9b283510bce2eac2cf4021963e15cc0b785f7006a04dc013804509fe05443138111110a06dc853802102b614f40188e670e2e055c277818d1d8a06a48ca8a9b16d62a9c183874082af05440ad816f026e189c7338717006214f44428d6d214e04fc026811b01c205c41a88239046a1eec4598a9b1a7a0fd208dc4a3023504fe0ad816f026e05443138e670e16429c1c68297027e160408d823300ba05c40e9828b250d046e3b98865089213f423b4021963e15cc0b785f7006a04dc013804502a2044444281b7214e159408d84ef031a06a40b881590042013447c891d123e055c38b8b6b1c420cac5598400835304443b281510c4e35b48538351017a42fc0f48b251ece2b8456a86e10e2e1c541e485f482b306342b990a709de159409b81510c4e05bc08888850f0a2c7c6b6817101fa049413c854114c62ac45708319123e2dac4398307117e0a143a0845908ae2aa452c83a88237159458f857302de17dc01a8137004e011427f81510c4e044444281b71ada429c04f804d019e03840b88351047208d405e8d371e421da4248811b15662b54571906107ea23e4217411b93fe38848ba827d0f75038692c8233057602b2067c4a3019d00862b9816f0222013458f85f7006a04dc013804509fe054444281b70f0a35b48538ae315c229644f98e211a7a425c29f8d7519a234ac010826114560c5c28783871a8e112c09281d505c9027e1c682970b02033c92c805d03a6057c0cc8017986e005c04f8f4d058d033e432838e808b05440888d6d214e0d4c00d845115c20c3486488f906362b544f981e9070e1d9c3b480b504a5009e01a81370bee15cc0b78111110a06dc58f80cf004e0134022815b01c2046c85386290bee22146b68351047208d405e8d371e421d9c3b4849102b21c44459825307ea02d48a04159a14e1b6c2fb88851ada2474115809315c6115c42a8e2104aa23a4261411b82b6105c09b85f7214e05c471b8065024a1c4438980bb00823c8c52a8a5b1a3625c448f889b16d5038620b857302de221485384a9011213bc133818c811312a43b980db00b60354433846d093a0d8404440458ae605bc0888027009a033c20b8661006a04dc2fb8885036e1e1458f90a70aca1a3c02286db023605c407084ef031a024c4b585b70d6a1c4c5b58e211d05046e31485f7110a35b48538351047208d405e8d371e421d9c3b4849102361c441df88b3146a0fbc1fa411ba14e1b6c31485f7110a35b448e822b01262b8c22b885500420984515815881c315cc1f081b680cb429c36d85f7123a08ac570844b149a2ba43644045882e15cc0b78885214e12a402284ef031a1d942db825b15362b849c28156808b036c022806501a9011606d8461074d009e06784170cc200d409b85f70ae605bc0888885036e2c7c8538027024a02ec02284ef031a1d9465f85b70952096c54d8ae1123a247c0ab914b092229ea022c137024a02ec13285f7110a35b4853829701b618a436d804502b6191465f8a5514b6297c52c88551a3633f455a89b515aa247448f818319a20fd43858713002a27044f588b302e2070c16e830b11e215a43dd40458c5202ec13285f7110a35b4853856501e605c41a880bd0352) (ReplayFast.packedGroup 6 0x1c5c7108d1b221201a2007c5730002007c171800e802f0754088857302de17dc44280130002007c85386a901fa01340cb8e3705ca0544062844b24b204dc0b48623022215cc0b785f7110a004c00090a70946033c3ac84ef031a1c2c765826b12dd004e2b98945036d003e71b8196800b0d7c0264001928a0002001c4611e0d00062b985f702de2c7c6b690a700421ebc00087850ee2004c00b8417001e05443868005026e0a040c6802702e20d4400180bd008d009e2fb8573214e05bc140818d0e1a18bc3b88b1f06d6019443f888b027a298c02f4005802617dc00781510e1a009c0268017000200842b9816f163e35b485392cd02b601148318ae315c227fc6d08d3d1aea2a0400284ef031a0f74a1581e70656130c01b83b702e20d440778491075d00de0a8870f024900168538b1f02a2418c5708d3d150215cc0b78d75149a2b8c6d092cd02b61c3431784170f5e20540f7817106a200dc4f38125000a47ec35f883d0b22035487b92310e95001631787851ada429c36c86dd0e9609540ec89b7133e001429a84e70ce21b1c077814e808b009c0008021259a020c0ad80130bee003c0a8870d0c5e013400b87710ae605bc58f90a710fe0a3c446888b03de118c0b88351220248c40228125008203a401b840b0662298c53584911a7a28142618a81137e0672022c74b012230dc57792f90761003e013804d002e105c0098001004215cc2fb816f163e35b485383c102b6013c00781370db6018c02284ef031a024c893896d12d61c443898ad7156a418453e832b08462dac12f83510179011685385f70782056c02686db00c6105c3b887851ada01140b88351046a02f402387110e2622cc1fa825f15ae2ad4830406390aa18644b64047902a1b6c31487af0126247442a885715c62b8417582f513ce293409e89bb00fa1afc14684e7033616344cb404586d6011c032828d0e1604241fb8d98801f15cc1e0815b11da1dc485386871442003c02285ad06c213bc0c68063074a05ec035870b0cf6155c9d6406b8ae605bc8538ef328561b641948b0309aa1d1421e406394420d8434385ad11da105c2b9816f214e05c41b58add22620bec12c83d700c61b644b6896b1de6185c1dd40638d0e2c0c7f580e3057a4f2a027c5f70ae600840008013002e0f040ad8661004e013420b87710f0a1ebc0b78b1f1ada429c43f828f110622344458045026e18a4023817106a202f4001891b0e260f1c261806907ea26fc56a8acf135e27fc4f38d1b075a08c44cb8fdb000a1be44b4400386a202f436d862911162234441887f027a27f45708dcd078e01a44dc83f515aa2b3c4f38a2500fa1afc0a784e70006265a023d0a7008a04dc36d86290ee212b424b81251cde02ec65f8645107a296403c8ad5217201ea022c3e10d0e003c0f640358d1e154443d4027802e004c0008785004215cc2fb816f163e429c7458171004e0544317870d006a01148318ae315c2368469e8037024a011c09b804f03421b64730818c808f1014317835120c62b8c4f38da114b21c346b690a70db6024c829883d144e0252022c1510e1a18bc13284170f5e15cc0b78b1f214e21fc147888d11160114031883d034204dc1b480f5197e069408183c6808b0544386862f06a2049407480371a1e05045358491140a01a48ba89d103c500d685392cd01f604dc0e38124804f2c7c01080171d1605c41a88265002600043c285730bee05bc8538027006a13bc0c680450e221c4c02381370db6449c08c896b15aa1dac3b6848f13e6094c45980b51042271c107906e808f17dc2b980210002004c00b90a7163e05bc01a84ef031a01143858027078223b4745817106a21a1c5108127087a16b433f8361162e113c500855a808b15cc01388ed0fce1dc40b790a71de6024c36c8137009e1a1c5108b030b5a0d8421e80e308d62baa01ac8ed1d1605c41a887e704ca429c2d181d115d608ec0c28125026e18a405e80bb1e4632fc52a8a5f10aa27144fc82e10711009e47687e710fe0a3c1a182ad00ee2e642ac929315d60d840e6816100d5005e0098001004215cc2fb8b1f214e065c27f801b15c2005c0a8870d20c60a7443f8b4102e1005e853801b13fa1f9c3b888ed156e05c40238d212355004e00080210ae617dc0b78b1f1ada429c00b818d051e009c20b803502a202e40268145026e189c009815b006201141a88235024602f438b813a808b17dc009815b006a05442b98145026e189c0b78031017201340108001002e0a3c0138417031a429c2778b1f1ada05c414c8125017601040228717021a2b8c5708ae514b227cc6d08d3d156a141410284e319a20952086ce6516d621cc18588bd12ea09da009c145026e02e4026803502a2008400085730bee005c1478027082e06340b78b1f214e043438b8715002605c41a88235017a04ea009c7e50ee223bc1b5849705320124009825908d6199a009c2b1092e0dac3f2877108721294009410d806a05440a281370172008400085730bee005c1478027031a05bc58f8d6d214e38447798ae10db234f477c844b021a048c0b8410d8fca1dc447782b1015a15ec55f846b021a3c143d641458172013401080010ae617dc00b828f004e06343b8816f163e35b48538639259a127c0f7815b02e20d44060870b09a20c940af8707028a409432e85250a3a)))) (q (q (ReplayFast.packedGroup 6 0x12cc8c68ba51646029c0324127867a0002091c00101a20476000806f0ef202d40e283b3098a013a08dc00100de06cc05a8428818b14bc29480c4822b00041b18506821f000424f869b0016195432c851f253d04362578326814f11b488d80a6803b007400040c780021f9c063410980020cd4037810881ab00041b180d509360372083c00111de0f9c128928f05ce0fc40258225020d04260008289066a349c17884e10bc21474025805d22c6047417b818e81970754254869301961d64383831c820b00043f39075231a14cc0bb40a38002129c53f80cd22c61cfc051403b80022bbc23987710fce00ec0634103800223b4254819f082a040c8b1868508da12fa081c00111da1054349838a81fb000434381fe81f7000468987a50f562a1c918865d0caa01b45a885a9048903d600083fb0d3e0a9a079c0010cba19643d0851d0be1003e00087710f9a02d429680f300ba11b400782b912621f2c1a640f380022a1c5a881910cb901c641e807080f700041f2836311de34cc70b900d09a212c403d409b81ba142404d80e380020f941b188ed07a634cc34284a119a5036631c875f004901e6000806f11de0d8c26483ff038a228c02d85a5106e40f416286ed00f1035600088ed0ef20f9428483c51a660f4408388a30685001e00086870cee001c51083f911da1a3432a804b0522244c898824f2569013e000916308da013c2398176819700041fd869303aa3eec02c40c580021de4476852680672ab401940bd80020f9c12140bb8a06000205ccce7000100d63f98034816f1a6c10540b58ef2016c26580b6807344c401c81bd09d9027e47781f0812b00043f28fed0f2a1e9a048c0012462092402e407ba03e0d1203cc00107ce08f203bc0a5000101d66a58000803f48ac3d285d5003d01c63148c0c80d7000406792710b12122c253818709a1004e3b98012808f00041b183e51e7a011c2c44065895214b416984a701ae4774320406180020f9422691a909520024478836304423d0c1ff858b267e44dc06b8f110946446c18e4059800207541fd8db6808f149402d877310ca05fc023402189460164010405f80be11b4296405f8ade1cc2027c00108da0622010c773004211240278aef26c9013e03a84af22aa0c72023c0010f9a1eac1108112801f0004292851d0f42003a022c001093e074c23980d3033219741b384b68087000424f8773166616c40ba852b087500de00080210b1100be000877300520f94478868f07e62b7402484131be2145c86a867a8053000434182e30641009e23681f68043016c3b98aef089248aa00fd3b3084a0d2200dc0011e8609741e5401780020fe4110829b01a62bbc0be401387960002007d16300da4692005c0010d360ff2004c00111e21a3c56e8df10715001e000821d042648c4137400586ee000601f8945000e000400f85f7000a0544004800b06be01345a08395035e21fc84d857e8017002400281510ae6001c000801f03aa002c0cb83b70532009c09b400b90ba04e2004c00502a215cc2fb80070002007c0b78b1f214e002c085884f001204941af804d1d16036427f815b00364c341ee8a6315c22b54864800f00861c343178cfb20d6165c208400f800a15cc0b780070002007c004835f009a3a2c27f85f7214e2c7c00d8ae121920544085884f001603640ad83dd061a130c4f48451031a0a3c64783331d95002600585730002007c00388ef07b204540ea8009032e0b941f488b51a9e496412b8d6f0a3216843bd8abc8013429c2b9816f0216213c005800502a217dc0038001003e0e9458f82651d1603641f184ff02b6281c00d83dd15c2432418684c2800b001c000801f001212b455b8004801317dc000801f000e23bc1ec8b1f214e002c3438a2115ba28fc1e8913111b60dac065825909fe155c1e6801b0cf62b8433c4007928a004c08880010ae605bc58f90a70bee003c092835f009a001c0a88071026e189c004815b224614f400b84ff027e13bc0c68ec523962a6c1bc8ad0802f15044428353003613cc5318a9b15c21d9c3b4915921921042004c00f024a2c7c000835f009a001c038813702a204442b9816f0bee22140098785003e0e942b2800909fe056404f870d00c9002608881510c4e15044428d6d214e0d4c00d8b3d14c62b843708a51123e0c6c4c18ad5145229640f48e031a8d001e000800f06be013409281110ae605bc2fb88850026007c1ec8b1f1ada429c478801702b6008424b836b0602043c6b58105116a00bc2f387230aa6037c09b822f09ae19ec05d80290db600247918cbf00c620540d68a5514be215c0a1816b19fa289472a8df702da1edc3b480068053154c39180890506133c45693b48043004c088857302de17dc4428001001e0d7c026801702b6049400f83d9163e429c27f80610036114409b8a3915622b8405d891f21921214246802f0eea124c0b785f7110a247433090a714f617bc29d842d0ada20f427784f709bd005e000801f0ae62c7c85380f3005212ac27f81370db61144115870b0675003e2b985f700260444000801f02de429c0ea801702b6003c0a88021009a065c10182e50896496408d84ef031a3ccc48740218222005c0ad800f02a214f42b9816f022a17dc4428001003e0e9458f8d6d214e099403883e3026e2824507862707ea15047338ad5159e) (q (ReplayFast.packedGroup 6 0xc341df84190b76294c5588ebe819315cc853816f036e036c088806b031a1d942c981370012054431385f7110a032406584ff083a04f206dc1930b2606640ab827703ee08f40e581ad01ae128c16b406b8ae604440db800902a2164c09b85f7019e070411f804d01de033c0e0823f0b2601ac06581cb01b601243cf824b0e7e1d0c2c740758ae6429c08881b7001205442c981370bee20f42778773019e01d402680db01df05c408b8239025603860b790a71ada05c444284ff04da3e2c2448ae315c227fc6d08e211a7a0ed403380ef090d036e0e087730326090412380cb039603840d68b2f08da085a004c5930d1e12a400481e902e2058406d818d02e6055c13b87ff029e06a40ff855c82e705bc85387650bee22140268e9504b62a6a06dd0a702de05840048171095217dc44280db019e13fc13681c11f16122411f8ae315ca25ac02689ff156a1b6445d8bd50c2a1cbc092416182de15cc853800902e212a434781e90bee221441e84ef0ee6036c06780750382013411c822707b20f7c0c3812502c206ba03ec16f1ada2214314807d02e6079420d8147083e1d9c8f9422782e213fc1368e2682df15cc0b741fb91a21e2a039cef10bee05c427f848904da049402083df0cc2050c22786850a6240c451c8a371482284c68d8ca9136a10ac0398b6d060a46aa0f8cebd02a1068e036810b0cba48cc27b805b1676089c664817b15ae112c143411fa14e3a6c4d7912f023e07f40d140d9a14e35b40a880e9031a056c08588e5050e060406c8a8d152a346c6cf89b31d8207ec09083c908f1058e0378162819b23b412e80cd03e209ec2b0877b052d03468538d6d0dc6083c17589e301a20dba107d0a71ada1b84371825e81a31c5c38a88b280ef0344119869f00ee4a04109865b118e0912106ce231239079e8538d6d0216386c2868254837306e40f384cb038101c636d8071121907e6527907a834702a40bd418b82da338a0b5c77302da05a4464827115de062c0fc40db8ee605b404480db02d60aec6e39100826b1a1c10681348273016c0b081a2801b1de40f6816d001a0b1c0c5858102720d820cac16d04b2071437d8278821b05b47a6810d09a1058e0b68169029e09640e28163041e132c13c81950ca212e42f284f5084e0c92121c77902da05a40a78259038a01bc0b182710df609e40ca86510b520bbc3e884f4819b23b40b681f1051609ec3bd8167019908961218c5f02f5080e0b480ad18be08920f6c4990582090a0b1c20304dd03c63898491124103360f6816301e100060668000852f0e7c000429589e20002149c35900010a462be800085170a7c000402386960002002c005004502860508000810b021400042899a260002006c00d000103e607c8000850b2fc4000427d8aaa000213dc295000106560ca800084e309c400042798672000213bc2b5000109be22e800084cf10dc000425d9b260002064c0c9000104be002812e84b329e4000425789ba0002127ca870001092e2e6800084931e5c00042478b120002122cba90001090e3a980008483122c000423f9392000211ec3f3000108ee7df800083930724000423788520002119c927000108b6583800084570f0c000422588f60002111c34f000108865638000843f0ee4000421d87d6000210dc4eb000108665da8000842f4314000406d80da000210ac6ed0001084e8b18000841f0bb4000420d8cee0002105cb35000101be037800084130cd400041c5838a0002102c56b0001080e7fa800081ef03dc00041ffa0ea00020fcd041000107de7a1800083e33bd400041ed880e00020f5c1eb000107a6768800083cf3e6c00041e5800a2c6a0f1d12b00010766718800083af2bdc00041d38ba200020e8d19b00010736259800083974cfc00041c7a51e00020e0d271000106f694a800083734cc400041af94fe00020d6d1a9000106a689b8000834b11a400041a3a1ea00020d0cb6f0001067679e800083372b4c00041999b0e00020cbcd330001064e1f2800081a7034c00040d181a200020c8cca30001063e1c8800083130d8c0004187873600020c2c00508b505f6002820c82f70e840004177874600020bac39d000105b61b2800082d7119c000416988be00020b2c47100010586111800082bf086c0004159843a00020abc2210001054e1098000829f0fe4000414b87ce00020a2c3fb000104ae8d08000814b000424f80a480bf00043768ac70b6a04aa02bc0010b1249c402b84a709161f7402f90c482830004476927100ba088c1cd84eb07021efc3918aeb10160cdc26a82f915de06e209fc00103aa0d3c5b787730d2603345838aef22d504f6311802109461cc4385872e819700041b1858900ae29fa04dc001022a1c8c1b185150135025e00088ed0d26032c1c585810ab2085c4508096827716cc09cc8a3093a2b0209ac6871009049e34d800b0a961d3459440c794420452062c00103aa4572061c771018d00462548010817f143448683550dba097a008c00101ee031425185a6800f00040938687000e48c437d847127d6004421440af8002243448786d90896002c8bf80190329029e0008693044202fc0ea80a700b621943d585db0bbe146c1ed875901862bac15f80ae814f00041109271231a34c45d2916315de01742068135282e16f4260406580020884254802124e2) (ReplayFast.packedGroup 6 0x2cdc4ee800501ca069c546842b19520784157403782de006c445888d026e042c01082650c4e073c01387610ec63a6c4ff8da1088619ac8ff871703b500ce01f8009029e048c037811d009602d406981c5046e01740c78081068207643e382a0805f02ec004402b8bee00fc004800d0012006c85380bd02e200cc0a880f7024a03a42b2810b04ca13fc08d826d026e189c0158c9f15c62b8452c8da113ce34f480d866d0a8a28bc4f281e6805705bc0a881370c4e0494074810b111a222c01389ff1b42279c8ff831911ae3b92013c16f214e35b456a8ae31d820c6a010c16f214e002441e884f0412042a00dc7af0013002401f40178ae600f2009d0a702de042c09b81f5025900264a2857302de429c08885f7036e2214009801b02e20024277818d0eca005c0cc806a802f05bc853876502e2221427f826d09123d444b586b9026100262b9816f003605c400981110012056c2fb8885036e005c0268239004212ec0a840218ae605bc85381b7001204440ad80130036005c089822302e2013411c80830ee617dc4428135026e009c31486db02da05a40108191090a2d12014c145027d00863b9802102ea04fc06b4021a14e04dc0ad83d9028a049406b804102f607f413a89d514ae34f4038401782de15cc8538d6d02e217dc4428199029e005c27f81371f16122436d8ae30362376452c8e2102a2114c76f80a70ae9006e0b780130012056c08885f7110a00840c6801b0056054200dc573036e064c00481110026008400d8113005d006e2b990a709de056c2fb819903ee0a1427f80a9089600a40a8801b026604da010c57302de064c009800902b606dc2fb81110042044c01b804322460542021c57302de429c6b68111110a056c09b86db00c618a408981a1009a1dcc40a88f1082604ac26b84ff1b62060c48f82c313060c6c5228ad515ae2b3c2cf8e21156a289472a909720c2051a01bc1930312067410c4021a14e064c0c4801703ee0a140e981370152112c27b86290db6077c79840138ae6429c0b78d6d022200240ad85f7110a004c277818d0eca0084026803702e2083474a8a9b153e388469e8ae5156611bc8a59061108622ec7308ef90846083c5384037a14e15cc0b78013031a13bc004815b022217dc442803702a23b140148a9b09fe2a9c0b48ee7015900de2b981b7001200840898193005f068413e40218ae605bc8538d6d022200240ad8013031a17dc27785b70eca22140db819909fe00a40a8802102e247347c584890c322b8444781311a7a167477c90a111bd00a62b990a702de35b4277818d0b6e1d9429e8ec5232a106454d4021850a059409a8060802715cc0888009036e17dc010804d0226088c0098171047200a40a881170b02010c09b80e103da0b1a014c5730042013400981b70012044c0418089004f15cc0b7811102e208e42fb8885036e089c1ec83df027e0492009c57302de06dc00480210226088c0ad85f70222064c00981a102a2160402381370c4e399c385853709a20c940138036804315cc853816f1ada0444004815b0bee22140db8199002e13fc09b802902e209b47c58ae315c236847108d3d1dbe34ac0338e1b214226341308a6d0ece2594010815101da4562010d0a71ada05bc2b981b7033217dc0048017026e00a4136811109fe05c47c58ae1110a2b8c7108edf1a7a019c4c68021039a42846958e1b04c229b43b38965029e019425481ad01ae13b404540298ae606dc0ab81990042072a004c57302de429c08885f7110a06dc004802902e200bc0c6876500ae01ae0268e951846083202bc573214e13bc0cc809d04da046409b402f8ae6429c0b7802902e2002408885f7110a06dc3b9802f026e1b6c02b804d00d605443869063012608343a38ae110ae21543b48a4d00f901ae0b78573214e04440148171036e1dcc02b804d0472002401781370db615942fb88850cc201ac893809312d62b543888713091e38841bf84f880d7429c0b785730d1e198408881b70ee6015c0268009005e04dc36d8629005205c42b285f7110a20f442b885500d607b45758075024a01241ef80cb15c6247c06484850a42188c07c900f0b0d032e026823913fe388471487bb0a622dcc3d940c982de35b40b688852296060c48f80f1090a22cc00192c504bd01d60b48773028a095c11d81c90b520c4a035c16f214e35b442a885702e208e444284ff04da3e2c6ec8d3715c62b8422a87671c42293412f87bb1462103a02bc14f03d500be3b985230d3603ec1278aef2462034c32f402982de429c2b98009022217dc44281b7005213bc0c6802f026e1b6c893828112d62b540a884851c4223c4133822f045100be0c98189033a091c02d817e805315cc853816f001204442fb8885036e1dcc023823d026e013436d802902a21c3483180930e8e2b8c570885710aa3884526909700f900a62b98047032600a40d6802e801315cc0b790a7022217dc44281b70b2604dc00481510c4e01d4035818d0eca015c0b880c909fe06640268e9515362a7c7108d3d15ca2acc695890d2296418406840c9a14e05bc3b28885083a3e2a02bc57300d606dc2c981930192015c0b481a502720a4412040578ae6429c6b6816f036e164c0c980c9035a17dc03a806b031a044406d85b7009a1d9409b800902a2189c2b2888509fe1074108846f00ae))) (q (q (ReplayFast.packedGroup 6 0xa24109818719de4ecc2ed8a89106e0afc575401f8012016c07f828d000a08b47e085a917a5005e853800911da0014026815b010604dc36d80030ef2082c3d2908d09ee14c40148125206234948454013a14e002409b86db0c52000c3bc87e500261fb40a840138012001400187e5043e067a008c0090006001402680f5024a2c54007c0fd02a1001e004816f005e05c42fb84ff00060014026810302a2001c0ad8083001e04dc3138031004e29644ff8155024a00444328aef10ce028a008c0090022051409b80030ef2004c109804f08da020436c909d1cb5004e00480030ef223743e1883308924ecc12781ae80230024001820b04461de400f400f8012000c24f804515de086400780f2800f00240018005009a1f9496680cf0446087c09b81af0c4e04941ef91a3137a1c544ff802680073bc4853816f0216000c0ad8013002e00fc004800702da40b40a8801102e2004c001815b0bee0014026816903a2049402080e907be09cc68780a9090a0892008c011000d005e09b86290251000e0b78d6d214e00240018137002617dc085815d0e161c3464e8150800700fc853816f001217dc009800702da40b40a8870d0d36042c4278005009a07441018125009205c41ef8003090a0d847f28d530a9e18845718a8d0b0e27fc27b81fb198d000e0b4869b02da000c46484088027005c004800d000f35b4853816f0bee042c4278005009a205427f8007026e00840ad81f5004a18a436d912700262b5456788d10ec21d8c0ae82111d36296450887110e26214c7dc8649098601a4129808f016609544f1806300a2246c21540258ae605bc8538007026e042c010815b000a03742fb802502a2461436c8033005600fa019d0a702de13fc002810b109e0134108815b07ba04dc0b8826d0912009c0e78e9b13fe1d843b18fb9088647fc13483ae805700243bc8189032604ec51f837500f5009601f8573001205bc85381370216056c254800501ba086c476808303ea013406a843f004a01cc26886d923f9009600485730d2607540a28097045900860b78d6d214e001c09b85f70216005c010802505d20542012c16f214e00242fb8007026e042c42780170042449c5678d1b09fe00940b88b370e163272012c2cb001100868538d6d02de1594003813709fe17dc085884f000a013440a801d02a2189c108802102e209b4244802515c62b8457289ff13ce34f45098ab50ec21d8c69581e71c3614344ee895d04be0abc076842b23fe0ebc0a4826b0b3500968538d6d02de1224002810b109e013410886271d8223e4261831b004e293c56b8acf1d3627fc4f38ab5072e1d8422191ff075e09ac13488c30f26142c30d402180121de40c488ef032604ec51f8375043a385c04f900d0071007628a8008800f00fc0b790a700420014003808302b613fc2fb810b109e013400e81510e1a18bc1ee8211004a05c459b8a0b15c61d843b18da108863d1a012c16f214e35b4085884f02a213fc2fb8193018a04940128fe51a1e2b840738d3d017e22ca012c16f0012429c6b688ef09fe17dc085884f090a260c0cb80bf01be0c3a00ec573000a001c06e801c8043002400384ff0bee02ec13680090ae6001406e801d02a202ec0b8848902b601343bc849f014a049402080e907be26ac4de80a913fe19745718ab90b5d007600480050525001e01f800902de15cc8538d6d000e13fc2fb810b109e00140268779102a00840b8826d0912084400e81510e1a06fc7f291170e3e1b7c36e8ae10ec21d8c22982551426051c4ee9018803b00243bc88ed003a2372010c009000a06241658193033a008404f80490336049c0364021842a08841798090800f002427f85f7017606cc1368213000e04940dc803e800f0024853816f1ada06cc109902d02a202ec0b886390216213c002804d01d20f7c7a489fd13fe2a3c69e8ae3093e0cfc486890f193e2cdc7609233004a0f1c38580a9119e261404c84d0800b3bc42b98009000a082401d803e800b05bc6b690a70bee0084132881502160014003801102e200ac09b86290db6449c56a8ad7159e3a6c52c8ab51a3628948a580f10066056c0fa8fb900260df43248763138e2914241817d00a610d2019c5f7000a00ac09b8007007e429c0048021224e2b546d0801102e21de407b8125006a05443868f72805700240038243007d004624a8008800f05bc6b690a7000a042c2fb8021102a13fc00381370c521b6c8938ad5159e346c508801102e209b424481ab2296327c59b839701e2356c1e3814d13be3b0c2158453055d00460b790a7001204dc05e8e9f02b5001e004857309fe00142fb801102e2122401f814f005601dc00381f1024900ae00487f3000a17dc3bc802b016e0542015d0a7029e00847f28ae11a7a02ba008c009031202f40e381bd04a2052c0dd8431051a004465084bd020e4e0c02f9214802300242b980bd01aa01e2002c0050012003401f4005805617dc27f802f02e209b4019813703ea0014008803e800b429c244810b004209944b58c9f0dc21b8c5718ae11d3634f4002890e802300240b790a7029e056c085813703ea0084446888b006e05442548011024a010c74d8a591f721e2c0fe88cf1d3e191c36c80a90b4e07040bb404382de429c6b68489021600841328815142a2b545718d2b03ce386c286890f0636) (ReplayFast.packedGroup 6 0x1b7c36e830303ca054416f8e0b152500362b980010006429c002816f049a042c005800702e217dc1478f91091210744b586b9107d002e2b9803d0ae600040048d6d02de429c00280030016001c0b885f7051e00340b6819902d2067c0268151002204dc313801507ba004c56a8ad7159e296455a8aab1a36141442288bb1d82247c1e48255062a12143718a450882385415184d8802b15cc000816f0006001400d8009001600340b6819f02a2004409b862702d2001c0b885f7051e005456a8ad7159e36845558d1b229623e4760891f077e121451a8441054620743b5876d0a8a110c33640158ae6000400490a71ada00140b78003002204dc005800d02da067c0a884170bee0a3c77c8e611a5606040f282d505b6005440f881d0ed6005c5728ab5117e17a4653861a802f05bc00381710bee452c47c8ec1170e167200ac573000200140b78003000e05c42fb828f15562a9c5728ab111f23b041e481f8802715cc00080091ada429c0b78003000a004409b800b001a05b40cf81510332013420b800702e217dc1478ef91cc234ac0c081e505aa0b6c830808715622aec38a8717154e0c4440f881d077e4c7a008c5730002002400190a71ada00140b7800d02d217dc0058199009a4b340ad816d033e0544147849f021a050c003817103a204941ef80e900820f7431c841701821c5c00888cf11a21dac3b6823504a60e6453b89c3143a004c56a8acf135e266468d812101563f6a009c005214e05bc77c8e6103021b940298184802335b42b980010012000c853816f000a00342fb800b03320134966815b02da067c0a8828f093e001c31c80c10e160c942c8871702e2074409283df01d201041ee81311036096c2478aab135a0e6456b812113863be40bc81c2801b15cc00090a702de000c0028d6d0016001c0b885f7051e13fc1368f9109122b8c5708ae512d627fc69e8ab50db2428477c844b08aa003409b820f1f5a1b84033826114860044026801302b63a441088a7d0c2e167445981310eda259407591ff04d63d22009d0a7000600140b780010ae6002400580070bee0a3c0b884ff091225ac36c8f9115c234f477c844b002201343b887e50a2a087c0a88bd1024a051404a8187034213843d181c90aee098a008c009000215cc0618209040a0412006c5730002429c0028d6d02de000c2fb828f000e05c42448f9115c234f477c8455214225ac31c85c71d21002e01f8001214e000c002816f001a13fc126810b0bee002c09b8011009a07cc14a820700262b5c5678aab1a36008a009c005000215cc8538d6d02163a849bb86e303c900460008573000a429c6b6816f0022054400684ff0bee001c147824d001604dc085817104ca004c0ad8ddf230a07cc5468cc9151e1b8c68d8ad715620052009c0090ae600040a7816902da03dc115815902a602142c0816701ae1dec141854b03c6028413f4011800200242b98003214e00140b785f7051e0934005813702161454254815b03ea096c6ef8c9115c22a3436c80b0801700240b780030002001400684ff02d205b4126810b000e05c42fb81d1024a03340a8816301d201341ef829503fa002c0ad804101b2047c56a400b8012127c0b6816902f6034c124818702fe0acc005400d8002429c6b6800302de00142b9824d0216001c0b885f7051e3e442448ae1083a25ac41f8d3d09ca17049bb850d08aa0154524859d0bd23a42003c009001a07bc003400d807e001c0048e8b0405001e008803f000200146b680090ae6000c853816f09fe0034009824d021617dc1478193022a001c2f381370c521b6c8938ad515ae2b3c74d8aab0556377c40e90fd0e260aa415285950b320efc22a8a530c363b22009c5730002429c002816f049a17dc1478151152618bc20e400d801a004605c8008801b000427f824d001a04dc0098011007d004e2b9800102de429c6b68005000617dc14781510c4e107447c830d1cca0c6c56a8ad713ce2aac210881c8023000400185730012429c0b780051ada064c09b824d021617dc147811508fe038c080801d02b607d46ef81f319222a346648a8f0dc62a9456b8ab1103a026c2868a7d055209944bf400d89fe00fc000816f1ada00248538573000a000c126810b031217dc1478193000e0544087815b07ba075c24f80a515622b8404f88431cca12144c18433037a291430e81a309ae1672003c0090326031a002c0010319000e2b180018012000c002818b000100162fb803f1ada429c000816d02d200140a8802f02e2001c386862f001a04dc36d812f14b236847b98125028a383c0ba400d8012001c0178171000a054400080030ef2074409280e91a1e3db4242887f02d603e2003c009001a0002002c009000205b48164001807e251401f90a70bee13fc0178171091209b40028007002204dc314801302b6006452c8da113ce007c0ea81450002054467d8f2301be00b2000c4ff0bee00bc0b88007002204dc244801302b618a4136801913ce007c002808300061a4c0008aef002d007e853801b1ada122400c89ff14b21b6c31480030f0a00140268815024a0f7c79186432356023427d8231061100660b790a71ada2b545718d5b05860c6a00bc0090ae600bc00384ff0bee05c400884890026005c002808300061de434981d5028a016400080ff051a050400f801902be)) (q (ReplayFast.packedGroup 4 0x429c2fb828f000e05c4005800d026e1b6c8938093050225ac56b8acf0e221c4c0a8848f091200fc55a8d1b079222cc27f800f078206640ad804d20c2210c12a80110ed61db44b080b3197d0046000857302de429c0028003001a17dc0038171051e002c09b86db12d6122427f803f001e0664026912715ae2ad48308aab01261c4c3888119103a0d6c03f400f8ae600040b78003214e00146b685f70016001c147800d026e024c38881710db625ac247871309f2449c56b8aab0216093487e835d0231003601f800d15c234f4008400d82de0014004800d0bee002c07a8a93001d00466b68005214e05bc00685f7001603d400884171df239840c086dd03ca0b3c16d81350af2021a008c573000200140b78009024a00349668109009a001c2fb817109fe2f44007400d807e00042b990a7000a05bc006810b0016001c0b885f7051e00440ad801315aa2b5c5678e9b156a2aac68d912f163229f467480f1123e077430b82d100fd004e00280010ae635b40b790a7001a0934085800b0bee0a3c75093770dbe1b740f29147103206d2008d0a7000605bc002800d09fe042c2fb869b032a01340088ad515ae2b3c74d8ab51556346c1e78201225d00460008573214e00246b6816f0006001400684ff000e17dc00581d1049a042c75093770db2) (ReplayFast.packedGroup 0 0x7e25140008573001205bc0028d6d0006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2474790 : (runProg 6 (evenMask 217) (s2474790,get4 s2474790 0) p2474790).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z422 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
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
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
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
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3407 := (m.bitC 8 3 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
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
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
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
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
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
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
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
  intro h32 h44 h52 h58 h59 h61 h105 h112 h122 h125 h128 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have good : Claims4 f s2474790 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2690,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z849,Z3577,Z849,Z849⟩,⟨Z1416,(R Z4087 u60 60),Z1416,Z1416⟩,(R u71 Z1991 71)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z2807,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z983,Z3763,Z983,Z983⟩,⟨Z1532,(R Z4165 u60 60),Z1532,Z1532⟩,(R Z2220 u105 105)⟩,⟨⟨Z510,(R u128 Z3095 128),Z510,Z510⟩,⟨(R u7 Z1118 7),Z3916,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1699,(R u112 Z2369 112)⟩,⟨⟨(R u6 Z653 6),Z3375,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨Z1281,Z4018,Z1281,Z1281⟩,Z1839,(R u121 Z2532 121)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z2726 u61 61),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z886,Z3611,Z886,Z886⟩,⟨Z1439,Z4106,Z1439,Z1439⟩,(R u112 Z2042 112)⟩,⟨⟨(R u65 Z405 65),Z2843,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1003,Z3791,Z1003,Z1003⟩,Z1566,Z2263⟩,⟨⟨(R Z552 u44 44),(R (R (R Z3234 u59 59) u61 61) u64 64),(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u71 Z1153 71),Z3939,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1731,(R u112 Z2412 112)⟩,⟨⟨(R u7 Z695 7),Z3413,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨(R Z1320 u122 122),(R Z4035 u32 32),(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1879,Z2583⟩⟩,⟨⟨⟨Z161,Z2755,Z161,Z161⟩,⟨Z919,Z3660,Z919,Z919⟩,⟨(R Z1476 u125 125),Z4123,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2135⟩,⟨⟨Z448,(R (R Z2884 u52 52) u64 64),Z448,Z448⟩,⟨Z1045,Z3837,Z1045,Z1045⟩,Z1586,(R Z2299 u61 61)⟩,⟨⟨Z579,(R u128 (R u112 Z3298 112) 128),Z579,Z579⟩,⟨Z1200,Z3966,Z1200,Z1200⟩,Z1763,(R u112 Z2468 112)⟩,⟨⟨Z735,Z3470,Z735,Z735⟩,⟨Z1357,Z4052,Z1357,Z1357⟩,(R u6 Z1914 6),Z2624⟩⟩,⟨⟨⟨(R u7 Z294 7),Z2783,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z949,Z3716,Z949,Z949⟩,⟨Z1509,Z4149,Z1509,Z1509⟩,Z2170⟩,⟨⟨Z477,(R u121 Z3027 121),Z477,Z477⟩,⟨(R u6 Z1076 6),Z3882,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1655 1),Z2346⟩,⟨⟨Z618,Z3319,Z618,Z618⟩,⟨(R u57 Z1235 57),Z3984,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1797,(R u57 Z2496 57)⟩,⟨⟨(R u1 Z804 1),Z3521,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1389,Z4070,Z1389,Z1389⟩,(R u70 Z1950 70),Z2674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2694,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z860,Z3582,Z860,Z860⟩,⟨Z1420,(R Z4091 u32 32),Z1420,Z1420⟩,(R u71 Z1999 71)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z2813,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z987,Z3773,Z987,Z987⟩,Z1547,Z2251⟩,⟨⟨Z519,(R Z3102 u122 122),Z519,Z519⟩,⟨(R u7 Z1126 7),Z3920,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1707,Z2380⟩,⟨⟨(R u70 Z667 70),Z3382,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R Z1293 u58 58),Z4022,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1848,Z2551⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2736,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z895,Z3633,Z895,Z895⟩,⟨(R Z1453 u61 61),(R Z4110 u60 60),(R Z1453 u61 61),(R Z1453 u61 61)⟩,(R u57 Z2070 57)⟩,⟨⟨Z421,Z2847,Z421,Z421⟩,⟨Z1019,Z3805,Z1019,Z1019⟩,Z1571,(R u112 Z2267 112)⟩,⟨⟨Z556,(R u128 Z3246 128),Z556,Z556⟩,⟨Z1163,Z3946,Z1163,Z1163⟩,Z1742,Z2419⟩,⟨⟨(R u7 Z703 7),Z3427,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1328,Z4039,Z1328,Z1328⟩,Z1884,(R Z2591 u122 122)⟩⟩,⟨⟨⟨Z188,Z2760,Z188,Z188⟩,⟨Z926,Z3670,Z926,Z926⟩,⟨(R Z1480 u125 125),Z4128,(R Z1480 u125 125),(R Z1480 u125 125)⟩,(R Z2142 u58 58)⟩,⟨⟨Z454,Z2892,Z454,Z454⟩,⟨(R Z1054 u69 69),Z3861,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u128 Z1623 128),Z2304⟩,⟨⟨Z592,(R u128 (R u112 Z3302 112) 128),Z592,Z592⟩,⟨Z1213,Z3970,Z1213,Z1213⟩,Z1774,(R u128 (R u112 Z2473 112) 128)⟩,⟨⟨Z771,Z3491,Z771,Z771⟩,⟨Z1367,Z4057,Z1367,Z1367⟩,(R u6 Z1921 6),Z2628⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z2787,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z953,Z3722,Z953,Z953⟩,⟨Z1513,Z4153,Z1513,Z1513⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨Z484,(R u121 Z3037 121),Z484,Z484⟩,⟨(R u70 Z1091 70),Z3886,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1670 65),(R u112 Z2356 112)⟩,⟨⟨(R Z627 u69 69),Z3327,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u121 Z1252 121),(R Z3990 u32 32),(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1806,(R u57 Z2503 57)⟩,⟨⟨(R u65 Z821 65),Z3545,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1404,(R Z4074 u60 60),Z1404,Z1404⟩,(R u7 Z1962 7),Z2678⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2698,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z872,Z3589,Z872,Z872⟩,⟨Z1425,(R Z4096 u32 32),Z1425,Z1425⟩,(R u71 Z2004 71)⟩,⟨⟨(R u1 Z376 1),Z2819,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z993,Z3778,Z993,Z993⟩,Z1553,(R u112 Z2255 112)⟩,⟨⟨Z525,(R (R (R Z3181 u58 58) u61 61) u64 64),Z525,Z525⟩,⟨Z1132,Z3930,Z1132,Z1132⟩,Z1718,Z2396⟩,⟨⟨(R u70 Z674 70),Z3388,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨Z1303,Z4027,Z1303,Z1303⟩,Z1852,(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2745,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z900,Z3644,Z900,Z900⟩,⟨Z1457,Z4114,Z1457,Z1457⟩,(R u57 Z2078 57)⟩,⟨⟨Z427,Z2856,Z427,Z427⟩,⟨(R Z1028 u5 5),Z3827,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1576,Z2276⟩,⟨⟨Z562,Z3257,Z562,Z562⟩,⟨(R Z1187 u32 32),(R Z3953 u32 32),(R Z1187 u32 32),(R Z1187 u32 32)⟩,Z1746,Z2424⟩,⟨⟨(R u71 Z717 71),Z3436,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R Z1346 u59 59),Z4044,(R Z1346 u59 59),(R Z1346 u59 59)⟩,Z1892,Z2606⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2765,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z933,Z3690,Z933,Z933⟩,⟨Z1488,Z4133,Z1488,Z1488⟩,Z2158⟩,⟨⟨Z463,(R u57 Z2927 57),Z463,Z463⟩,⟨(R u6 Z1060 6),Z3874,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u128 Z1632 128),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R Z602 u5 5),(R u128 (R u112 Z3306 112) 128),(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u57 Z1220 57),(R Z3974 u60 60),(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1780,(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨(R u112 Z778 112),Z3505,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1371,Z4061,Z1371,Z1371⟩,Z1926,Z2637⟩⟩,⟨⟨⟨(R u71 Z310 71),Z2796,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z973 u52 52),Z3737,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1518,Z4157,Z1518,Z1518⟩,(R Z2196 u59 59)⟩,⟨⟨Z495,(R u121 Z3041 121),Z495,Z495⟩,⟨(R u70 Z1099 70),Z3904,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1682 65),Z2360⟩,⟨⟨(R u6 Z638 6),Z3335,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R u121 Z1260 121),Z4005,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R (R Z1824 u44 44) u52 52),(R u121 Z2516 121)⟩,⟨⟨(R u65 Z830 65),Z3564,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1408,Z4078,Z1408,Z1408⟩,(R u7 Z1971 7),Z2682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2713,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z878,Z3596,Z878,Z878⟩,⟨Z1430,(R Z4100 u32 32),Z1430,Z1430⟩,Z2023⟩,⟨⟨Z391,Z2833,Z391,Z391⟩,⟨Z999,Z3784,Z999,Z999⟩,Z1562,Z2259⟩,⟨⟨Z530,Z3211,Z530,Z530⟩,⟨(R u71 Z1146 71),(R Z3934 u60 60),(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1724,(R Z2404 u48 48)⟩,⟨⟨Z682,Z3405,Z682,Z682⟩,⟨Z1312,Z4031,Z1312,Z1312⟩,Z1866,Z2571⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2751 u125 125),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z907,Z3653,Z907,Z907⟩,⟨Z1465,Z4119,Z1465,Z1465⟩,Z2117⟩,⟨⟨Z434,Z2875,Z434,Z434⟩,⟨Z1037,Z3831,Z1037,Z1037⟩,Z1582,Z2281⟩,⟨⟨Z575,(R u128 Z3294 128),Z575,Z575⟩,⟨Z1193,Z3957,Z1193,Z1193⟩,Z1751,(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u71 Z727 71),Z3443,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1351,Z4048,Z1351,Z1351⟩,(R Z1902 u69 69),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2770,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z942,Z3710,Z942,Z942⟩,⟨Z1500,Z4138,Z1500,Z1500⟩,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨Z471,(R u121 Z2938 121),Z471,Z471⟩,⟨(R u6 Z1069 6),Z3878,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),Z2329⟩,⟨⟨Z610,(R u128 (R u112 Z3310 112) 128),Z610,Z610⟩,⟨(R u57 Z1229 57),Z3978,(R u57 Z1229 57),(R u57 Z1229 57)⟩,Z1789,(R u112 Z2483 112)⟩,⟨⟨Z792,Z3512,Z792,Z792⟩,⟨Z1375,Z4065,Z1375,Z1375⟩,(R u70 Z1941 70),Z2643⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z2803,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z977 u52 52),Z3749,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨Z1523,Z4161,Z1523,Z1523⟩,Z2214⟩,⟨⟨Z503,(R u128 Z3085 128),Z503,Z503⟩,⟨Z1105,Z3912,Z1105,Z1105⟩,Z1694,Z2365⟩,⟨⟨(R u6 Z647 6),Z3352,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1270,Z4011,Z1270,Z1270⟩,Z1831,(R u121 Z2525 121)⟩,⟨⟨(R u65 Z837 65),Z3570,(R u65 Z837 65),(R u65 Z837 65)⟩,⟨Z1412,Z4083,Z1412,Z1412⟩,(R u7 Z1977 7),Z2686⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2691,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z854,Z3578,Z854,Z854⟩,⟨Z1417,Z4088,Z1417,Z1417⟩,(R u71 Z1993 71)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z2808,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z984,Z3765,Z984,Z984⟩,⟨Z1533,(R Z4166 u60 60),Z1533,Z1533⟩,Z2221⟩,⟨⟨Z512,(R u128 Z3096 128),Z512,Z512⟩,⟨(R u7 Z1120 7),Z3917,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1701,(R u112 Z2371 112)⟩,⟨⟨Z656,Z3376,Z656,Z656⟩,⟨Z1283,(R Z4019 u32 32),Z1283,Z1283⟩,Z1841,Z2537⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2727,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z889,Z3613,Z889,Z889⟩,⟨Z1440,Z4107,Z1440,Z1440⟩,(R u112 Z2048 112)⟩,⟨⟨(R u65 Z408 65),Z2844,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1004,Z3792,Z1004,Z1004⟩,Z1567,Z2264⟩,⟨⟨(R Z553 u44 44),(R (R Z3237 u59 59) u61 61),(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u71 Z1155 71),Z3941,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1733,(R u112 Z2413 112)⟩,⟨⟨(R u7 Z697 7),Z3417,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨(R Z1321 u122 122),Z4036,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1880,Z2586⟩⟩,⟨⟨⟨Z162,Z2756,Z162,Z162⟩,⟨Z921,Z3661,Z921,Z921⟩,⟨(R Z1477 u125 125),Z4125,(R Z1477 u125 125),(R Z1477 u125 125)⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨Z450,(R (R Z2885 u52 52) u64 64),Z450,Z450⟩,⟨Z1048,Z3839,Z1048,Z1048⟩,Z1614,(R Z2300 u61 61)⟩,⟨⟨Z580,(R u128 Z3299 128),Z580,Z580⟩,⟨Z1202,Z3967,Z1202,Z1202⟩,Z1768,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R (R Z763 u32 32) u48 48),Z3472,(R (R Z763 u32 32) u48 48),(R (R Z763 u32 32) u48 48)⟩,⟨Z1358,Z4053,Z1358,Z1358⟩,(R u6 Z1915 6),Z2625⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2784,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z950,Z3718,Z950,Z950⟩,⟨Z1510,(R Z4150 u60 60),Z1510,Z1510⟩,Z2181⟩,⟨⟨Z478,(R u121 Z3028 121),Z478,Z478⟩,⟨(R u6 Z1077 6),Z3883,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1656 1),Z2348⟩,⟨⟨Z619,Z3320,Z619,Z619⟩,⟨(R u121 Z1246 121),Z3985,(R u121 Z1246 121),(R u121 Z1246 121)⟩,Z1798,(R u57 Z2497 57)⟩,⟨⟨(R u1 Z808 1),Z3524,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨(R (R Z1400 u32 32) u60 60),Z4071,(R (R Z1400 u32 32) u60 60),(R (R Z1400 u32 32) u60 60)⟩,(R u70 Z1951 70),Z2675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2695,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z863,Z3583,Z863,Z863⟩,⟨Z1421,(R Z4092 u32 32),Z1421,Z1421⟩,(R u71 Z2000 71)⟩,⟨⟨Z368,Z2814,Z368,Z368⟩,⟨Z989,Z3774,Z989,Z989⟩,Z1549,Z2252⟩,⟨⟨Z521,Z3158,Z521,Z521⟩,⟨(R u7 Z1127 7),Z3926,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1710,Z2382⟩,⟨⟨(R u70 Z668 70),Z3384,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R Z1294 u58 58),Z4023,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1849,(R (R Z2562 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2738,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z896,Z3635,Z896,Z896⟩,⟨(R Z1454 u61 61),Z4111,(R Z1454 u61 61),(R Z1454 u61 61)⟩,(R u57 Z2072 57)⟩,⟨⟨Z422,Z2850,Z422,Z422⟩,⟨Z1022,Z3806,Z1022,Z1022⟩,Z1572,(R u112 Z2268 112)⟩,⟨⟨Z557,(R u128 Z3247 128),Z557,Z557⟩,⟨Z1170,Z3948,Z1170,Z1170⟩,Z1743,Z2420⟩,⟨⟨(R u7 Z704 7),Z3432,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1333,Z4041,Z1333,Z1333⟩,Z1886,(R Z2592 u122 122)⟩⟩,⟨⟨⟨Z189,Z2761,Z189,Z189⟩,⟨Z928,Z3677,Z928,Z928⟩,⟨Z1481,(R Z4129 u60 60),Z1481,Z1481⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z457,(R u128 Z2896 128),Z457,Z457⟩,⟨(R Z1055 u69 69),Z3866,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u128 Z1626 128),Z2311⟩,⟨⟨Z596,(R u128 Z3303 128),Z596,Z596⟩,⟨Z1214,Z3971,Z1214,Z1214⟩,Z1775,(R u112 Z2474 112)⟩,⟨⟨(R u112 Z772 112),Z3495,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1368,Z4058,Z1368,Z1368⟩,(R u6 Z1923 6),Z2629⟩⟩,⟨⟨⟨(R u71 Z301 71),Z2788,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z956,Z3724,Z956,Z956⟩,⟨Z1514,Z4154,Z1514,Z1514⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z486,(R u121 Z3038 121),Z486,Z486⟩,⟨(R u70 Z1093 70),Z3896,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1673 65),(R u112 Z2357 112)⟩,⟨⟨(R Z628 u69 69),Z3328,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u121 Z1255 121),Z3991,(R u121 Z1255 121),(R u121 Z1255 121)⟩,Z1812,(R u57 Z2505 57)⟩,⟨⟨(R u65 Z824 65),Z3546,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1405,Z4075,Z1405,Z1405⟩,(R u7 Z1965 7),Z2679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2699,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z873,Z3591,Z873,Z873⟩,⟨Z1426,(R Z4097 u32 32),Z1426,Z1426⟩,Z2005⟩,⟨⟨(R u1 Z377 1),Z2820,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z995,Z3780,Z995,Z995⟩,(R Z1555 u32 32),(R u112 Z2256 112)⟩,⟨⟨Z526,(R (R Z3183 u58 58) u61 61),Z526,Z526⟩,⟨(R u71 Z1139 71),Z3931,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1720,Z2398⟩,⟨⟨(R u70 Z676 70),Z3390,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1306,Z4028,Z1306,Z1306⟩,Z1857,(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z2747 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z902,Z3645,Z902,Z902⟩,⟨Z1459,Z4116,Z1459,Z1459⟩,(R u57 Z2080 57)⟩,⟨⟨Z428,Z2857,Z428,Z428⟩,⟨Z1032,Z3828,Z1032,Z1032⟩,Z1578,Z2277⟩,⟨⟨Z564,(R Z3263 u125 125),Z564,Z564⟩,⟨(R Z1189 u32 32),(R Z3954 u32 32),(R Z1189 u32 32),(R Z1189 u32 32)⟩,Z1747,Z2425⟩,⟨⟨(R u71 Z720 71),Z3437,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R Z1347 u59 59),(R Z4045 u60 60),(R Z1347 u59 59),(R Z1347 u59 59)⟩,Z1895,Z2610⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2766,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z935,Z3696,Z935,Z935⟩,⟨Z1490,Z4134,Z1490,Z1490⟩,Z2161⟩,⟨⟨Z466,(R u57 Z2928 57),Z466,Z466⟩,⟨(R u6 Z1063 6),Z3875,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u128 Z1633 128),(R Z2326 u125 125)⟩,⟨⟨(R Z604 u5 5),(R u128 (R u112 Z3307 112) 128),(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u57 Z1223 57),Z3975,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1783,(R u128 (R u112 Z2478 112) 128)⟩,⟨⟨(R u112 Z781 112),Z3508,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1372,Z4062,Z1372,Z1372⟩,(R u70 Z1935 70),Z2639⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2797,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R Z974 u52 52),Z3739,(R Z974 u52 52),(R Z974 u52 52)⟩,⟨Z1519,Z4158,Z1519,Z1519⟩,Z2201⟩,⟨⟨Z496,Z3050,Z496,Z496⟩,⟨(R u70 Z1100 70),Z3906,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u65 Z1685 65),Z2361⟩,⟨⟨(R u6 Z641 6),Z3337,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R u121 Z1261 121),Z4007,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R (R Z1825 u44 44) u52 52),(R u121 Z2519 121)⟩,⟨⟨(R u65 Z832 65),Z3566,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1409,Z4079,Z1409,Z1409⟩,(R u7 Z1973 7),Z2683⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z2721 u61 61),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z880,Z3598,Z880,Z880⟩,⟨Z1431,(R Z4101 u32 32),Z1431,Z1431⟩,(R Z2033 u48 48)⟩,⟨⟨(R u65 Z396 65),Z2836,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1000,Z3786,Z1000,Z1000⟩,Z1563,(R u112 Z2260 112)⟩,⟨⟨Z548,Z3231,Z548,Z548⟩,⟨(R u71 Z1148 71),Z3935,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1725,(R u112 Z2409 112)⟩,⟨⟨Z686,Z3407,Z686,Z686⟩,⟨(R Z1317 u122 122),Z4032,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1869,Z2573⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2752 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z3654,Z911,Z911⟩,⟨Z1466,(R Z4120 u60 60),Z1466,Z1466⟩,Z2122⟩,⟨⟨Z437,(R (R Z2880 u52 52) u64 64),Z437,Z437⟩,⟨Z1039,Z3832,Z1039,Z1039⟩,Z1583,Z2283⟩,⟨⟨Z576,(R u128 Z3295 128),Z576,Z576⟩,⟨Z1194,Z3958,Z1194,Z1194⟩,Z1752,(R u112 Z2465 112)⟩,⟨⟨(R u71 Z729 71),Z3446,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1353,Z4049,Z1353,Z1353⟩,Z1905,(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2771,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z945,Z3712,Z945,Z945⟩,⟨(R Z1502 u32 32),Z4139,(R Z1502 u32 32),(R Z1502 u32 32)⟩,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨Z472,(R u121 Z2943 121),Z472,Z472⟩,⟨(R u6 Z1071 6),Z3879,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),Z2335⟩,⟨⟨Z612,(R u128 Z3312 128),Z612,Z612⟩,⟨(R u57 Z1231 57),Z3979,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1794,Z2488⟩,⟨⟨(R u1 Z795 1),Z3515,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1377,Z4066,Z1377,Z1377⟩,(R u70 Z1944 70),Z2644⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z2804,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z978,Z3754,Z978,Z978⟩,⟨Z1529,(R Z4162 u60 60),Z1529,Z1529⟩,(R Z2217 u105 105)⟩,⟨⟨Z504,Z3086,Z504,Z504⟩,⟨Z1110,(R Z3913 u32 32),Z1110,Z1110⟩,Z1695,(R u112 Z2366 112)⟩,⟨⟨(R u6 Z648 6),Z3353,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1274,Z4013,Z1274,Z1274⟩,Z1832,(R u121 Z2528 121)⟩,⟨⟨Z840,Z3572,Z840,Z840⟩,⟨Z1413,Z4084,Z1413,Z1413⟩,(R u7 Z1978 7),Z2687⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2692,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z856,Z3579,Z856,Z856⟩,⟨Z1418,Z4089,Z1418,Z1418⟩,(R u71 Z1994 71)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z2811,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z985,Z3767,Z985,Z985⟩,⟨Z1534,Z4167,Z1534,Z1534⟩,(R Z2222 u105 105)⟩,⟨⟨Z513,(R u128 Z3097 128),Z513,Z513⟩,⟨(R u7 Z1122 7),Z3918,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1704,Z2372⟩,⟨⟨(R u70 Z661 70),Z3378,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1291 u58 58),Z4020,(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1846,Z2541⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2729,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z892,Z3620,Z892,Z892⟩,⟨(R Z1450 u61 61),Z4108,(R Z1450 u61 61),(R Z1450 u61 61)⟩,Z2060⟩,⟨⟨(R u65 Z411 65),Z2845,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1013,Z3801,Z1013,Z1013⟩,Z1569,Z2265⟩,⟨⟨Z554,(R u128 Z3243 128),Z554,Z554⟩,⟨(R u71 Z1156 71),Z3943,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1736,(R u112 Z2414 112)⟩,⟨⟨(R u7 Z700 7),Z3424,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1322,Z4037,Z1322,Z1322⟩,Z1881,(R Z2588 u122 122)⟩⟩,⟨⟨⟨Z164,Z2757,Z164,Z164⟩,⟨Z924,Z3663,Z924,Z924⟩,⟨(R Z1478 u125 125),Z4126,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨Z451,(R u128 Z2887 128),Z451,Z451⟩,⟨(R Z1051 u69 69),Z3841,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u128 Z1617 128),(R Z2301 u61 61)⟩,⟨⟨Z586,(R u128 (R u112 Z3300 112) 128),Z586,Z586⟩,⟨Z1207,Z3968,Z1207,Z1207⟩,Z1769,(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z768,Z3486,Z768,Z768⟩,⟨Z1365,Z4054,Z1365,Z1365⟩,(R u6 Z1918 6),Z2626⟩⟩,⟨⟨⟨(R u7 Z296 7),Z2785,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z951,Z3719,Z951,Z951⟩,⟨Z1511,Z4151,Z1511,Z1511⟩,Z2183⟩,⟨⟨Z480,(R u121 Z3029 121),Z480,Z480⟩,⟨(R u70 Z1086 70),Z3884,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1658 1),(R Z2351 u48 48)⟩,⟨⟨Z622,Z3321,Z622,Z622⟩,⟨(R u121 Z1249 121),Z3986,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1799,(R u57 Z2499 57)⟩,⟨⟨(R u1 Z811 1),Z3525,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1402,Z4072,Z1402,Z1402⟩,Z1952,Z2676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2696,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z866,Z3585,Z866,Z866⟩,⟨Z1422,(R Z4093 u32 32),Z1422,Z1422⟩,(R u71 Z2002 71)⟩,⟨⟨(R u1 Z370 1),Z2815,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z990,Z3775,Z990,Z990⟩,Z1550,Z2253⟩,⟨⟨Z522,(R (R (R Z3179 u58 58) u61 61) u64 64),Z522,Z522⟩,⟨(R u7 Z1129 7),Z3928,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1715,Z2394⟩,⟨⟨(R u70 Z670 70),Z3385,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R Z1295 u58 58),Z4025,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1850,(R (R Z2563 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2739,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z897,Z3641,Z897,Z897⟩,⟨Z1455,Z4112,Z1455,Z1455⟩,(R u57 Z2074 57)⟩,⟨⟨Z424,Z2853,Z424,Z424⟩,⟨(R Z1025 u5 5),Z3823,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1573,Z2269⟩,⟨⟨Z559,Z3255,Z559,Z559⟩,⟨Z1176,Z3950,Z1176,Z1176⟩,Z1744,Z2421⟩,⟨⟨(R u7 Z706 7),Z3433,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R Z1344 u59 59),Z4042,(R Z1344 u59 59),(R Z1344 u59 59)⟩,Z1889,(R Z2593 u122 122)⟩⟩,⟨⟨⟨Z190,Z2762,Z190,Z190⟩,⟨Z929,Z3684,Z929,Z929⟩,⟨Z1486,Z4130,Z1486,Z1486⟩,Z2154⟩,⟨⟨Z459,(R u128 Z2903 128),Z459,Z459⟩,⟨(R Z1056 u69 69),Z3868,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u128 Z1628 128),Z2317⟩,⟨⟨Z599,(R u128 (R u112 Z3304 112) 128),Z599,Z599⟩,⟨Z1215,Z3972,Z1215,Z1215⟩,Z1777,(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u112 Z775 112),Z3500,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1369,Z4059,Z1369,Z1369⟩,(R u6 Z1924 6),Z2630⟩⟩,⟨⟨⟨(R u71 Z308 71),Z2791,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z962,Z3733,Z962,Z962⟩,⟨Z1516,(R Z4155 u60 60),Z1516,Z1516⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z490,(R u121 Z3039 121),Z490,Z490⟩,⟨(R u70 Z1095 70),Z3901,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1676 65),(R u112 Z2358 112)⟩,⟨⟨Z633,Z3331,Z633,Z633⟩,⟨(R u121 Z1257 121),Z3993,(R u121 Z1257 121),(R u121 Z1257 121)⟩,(R (R Z1820 u44 44) u52 52),(R u57 Z2506 57)⟩,⟨⟨(R u65 Z826 65),Z3550,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1406,Z4076,Z1406,Z1406⟩,(R u7 Z1967 7),Z2680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2700,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z875,Z3593,Z875,Z875⟩,⟨Z1427,(R Z4098 u32 32),Z1427,Z1427⟩,Z2011⟩,⟨⟨(R u1 Z379 1),Z2821,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z996,Z3782,Z996,Z996⟩,(R Z1558 u32 32),Z2257⟩,⟨⟨Z527,(R u128 Z3199 128),Z527,Z527⟩,⟨(R u71 Z1142 71),Z3932,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1721,Z2399⟩,⟨⟨(R u70 Z677 70),Z3401,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1307,(R Z4029 u60 60),Z1307,Z1307⟩,Z1860,Z2568⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2748 u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z903,Z3651,Z903,Z903⟩,⟨Z1460,Z4117,Z1460,Z1460⟩,(R u57 Z2081 57)⟩,⟨⟨Z431,Z2859,Z431,Z431⟩,⟨Z1034,Z3829,Z1034,Z1034⟩,Z1579,Z2278⟩,⟨⟨Z568,(R u128 Z3291 128),Z568,Z568⟩,⟨Z1190,Z3955,Z1190,Z1190⟩,Z1748,Z2427⟩,⟨⟨(R u71 Z723 71),Z3439,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R Z1348 u59 59),Z4046,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R Z1900 u69 69),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2767,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z937,Z3707,Z937,Z937⟩,⟨Z1491,Z4136,Z1491,Z1491⟩,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨Z468,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z468,Z468⟩,⟨(R u6 Z1065 6),Z3876,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1634,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z607,(R u128 Z3308 128),Z607,Z607⟩,⟨(R u57 Z1225 57),Z3976,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1784,(R u128 (R u112 Z2480 112) 128)⟩,⟨⟨(R u112 Z784 112),Z3509,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1373,Z4063,Z1373,Z1373⟩,(R u70 Z1938 70),Z2641⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2800,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R Z975 u52 52),Z3742,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨Z1520,(R Z4159 u60 60),Z1520,Z1520⟩,Z2202⟩,⟨⟨Z500,(R u128 Z3083 128),Z500,Z500⟩,⟨(R u70 Z1102 70),Z3908,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1687 u105 105),Z2362⟩,⟨⟨(R u6 Z642 6),Z3339,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1263,(R Z4009 u60 60),Z1263,Z1263⟩,Z1826,(R u121 Z2522 121)⟩,⟨⟨(R u65 Z834 65),Z3568,(R u65 Z834 65),(R u65 Z834 65)⟩,⟨Z1410,Z4080,Z1410,Z1410⟩,(R u7 Z1974 7),Z2684⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z2722 u61 61),Z35,Z35⟩,⟨Z882,Z3602,Z882,Z882⟩,⟨Z1433,Z4102,Z1433,Z1433⟩,Z2038⟩,⟨⟨(R u65 Z399 65),Z2840,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1001,Z3787,Z1001,Z1001⟩,Z1564,(R u112 Z2261 112)⟩,⟨⟨(R Z550 u44 44),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u71 Z1150 71),Z3936,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1727,(R u112 Z2410 112)⟩,⟨⟨(R u7 Z691 7),Z3408,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1318 u122 122),Z4033,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R Z1874 u5 5),Z2579⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2753,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z913,Z3656,Z913,Z913⟩,⟨Z1468,Z4121,Z1468,Z1468⟩,Z2124⟩,⟨⟨Z440,(R (R Z2881 u52 52) u64 64),Z440,Z440⟩,⟨Z1041,Z3833,Z1041,Z1041⟩,Z1584,Z2289⟩,⟨⟨Z577,(R u128 (R u112 Z3296 112) 128),Z577,Z577⟩,⟨Z1196,Z3959,Z1196,Z1196⟩,Z1754,(R u112 Z2466 112)⟩,⟨⟨(R u71 Z730 71),Z3456,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1354,(R Z4050 u32 32),Z1354,Z1354⟩,(R u6 Z1909 6),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2780,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z947,Z3713,Z947,Z947⟩,⟨(R Z1505 u32 32),Z4147,(R Z1505 u32 32),(R Z1505 u32 32)⟩,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨Z473,(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125),Z473,Z473⟩,⟨(R u6 Z1073 6),Z3880,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1650 1),Z2337⟩,⟨⟨Z613,Z3317,Z613,Z613⟩,⟨(R u57 Z1232 57),Z3980,(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1795,(R u57 Z2490 57)⟩,⟨⟨(R u1 Z798 1),Z3517,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1378,Z4067,Z1378,Z1378⟩,(R u70 Z1947 70),Z2645⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z2805,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z979,Z3756,Z979,Z979⟩,⟨Z1530,Z4163,Z1530,Z1530⟩,(R Z2218 u105 105)⟩,⟨⟨Z506,Z3087,Z506,Z506⟩,⟨(R u7 Z1113 7),(R Z3914 u32 32),(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1696,(R u112 Z2367 112)⟩,⟨⟨(R u6 Z650 6),Z3372,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1277,Z4016,Z1277,Z1277⟩,Z1833,(R u121 Z2529 121)⟩,⟨⟨Z845,Z3574,Z845,Z845⟩,⟨Z1414,Z4085,Z1414,Z1414⟩,Z1979,Z2688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2693,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z858,Z3581,Z858,Z858⟩,⟨Z1419,(R Z4090 u32 32),Z1419,Z1419⟩,(R u71 Z1997 71)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z2812,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z986,Z3769,Z986,Z986⟩,Z1545,(R u112 Z2250 112)⟩,⟨⟨Z516,Z3098,Z516,Z516⟩,⟨(R u7 Z1124 7),Z3919,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1705,Z2374⟩,⟨⟨(R u70 Z664 70),Z3380,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1292 u58 58),Z4021,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1847,Z2548⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2730,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z894,Z3632,Z894,Z894⟩,⟨(R Z1451 u61 61),Z4109,(R Z1451 u61 61),(R Z1451 u61 61)⟩,(R u57 Z2067 57)⟩,⟨⟨(R Z417 u105 105),Z2846,(R Z417 u105 105),(R Z417 u105 105)⟩,⟨Z1015,Z3803,Z1015,Z1015⟩,Z1570,(R u112 Z2266 112)⟩,⟨⟨Z555,(R u128 Z3244 128),Z555,Z555⟩,⟨Z1158,Z3944,Z1158,Z1158⟩,Z1741,(R u112 Z2415 112)⟩,⟨⟨(R u7 Z701 7),Z3425,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1327,Z4038,Z1327,Z1327⟩,Z1883,(R Z2589 u122 122)⟩⟩,⟨⟨⟨Z187,Z2758,Z187,Z187⟩,⟨Z925,Z3665,Z925,Z925⟩,⟨(R Z1479 u125 125),Z4127,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨Z453,(R u128 Z2890 128),Z453,Z453⟩,⟨(R Z1053 u69 69),Z3854,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u128 Z1620 128),(R Z2302 u61 61)⟩,⟨⟨Z590,(R u128 Z3301 128),Z590,Z590⟩,⟨Z1212,Z3969,Z1212,Z1212⟩,Z1773,(R u112 Z2472 112)⟩,⟨⟨(R u112 Z769 112),Z3489,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1366,Z4056,Z1366,Z1366⟩,(R u6 Z1920 6),Z2627⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2786,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z952,Z3721,Z952,Z952⟩,⟨Z1512,Z4152,Z1512,Z1512⟩,Z2188⟩,⟨⟨Z481,(R u121 Z3036 121),Z481,Z481⟩,⟨(R u70 Z1089 70),Z3885,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1659 1),(R Z2353 u48 48)⟩,⟨⟨Z625,Z3325,Z625,Z625⟩,⟨(R u121 Z1251 121),(R Z3989 u32 32),(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1800,(R u57 Z2502 57)⟩,⟨⟨Z814,Z3543,Z814,Z814⟩,⟨Z1403,Z4073,Z1403,Z1403⟩,Z1958,Z2677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2697,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z868,Z3586,Z868,Z868⟩,⟨Z1423,(R Z4095 u32 32),Z1423,Z1423⟩,(R u71 Z2003 71)⟩,⟨⟨(R u1 Z373 1),Z2817,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z992,Z3776,Z992,Z992⟩,Z1552,(R u112 Z2254 112)⟩,⟨⟨Z524,(R (R (R Z3180 u58 58) u61 61) u64 64),Z524,Z524⟩,⟨(R u7 Z1130 7),Z3929,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1716,Z2395⟩,⟨⟨(R u70 Z673 70),Z3386,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1298,Z4026,Z1298,Z1298⟩,Z1851,(R (R Z2565 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2742,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z898,Z3642,Z898,Z898⟩,⟨Z1456,Z4113,Z1456,Z1456⟩,(R u57 Z2076 57)⟩,⟨⟨Z425,Z2854,Z425,Z425⟩,⟨(R Z1027 u5 5),Z3826,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1575,Z2273⟩,⟨⟨Z561,Z3256,Z561,Z561⟩,⟨(R Z1184 u32 32),Z3952,(R Z1184 u32 32),(R Z1184 u32 32)⟩,Z1745,Z2422⟩,⟨⟨(R u71 Z714 71),Z3434,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R Z1345 u59 59),Z4043,(R Z1345 u59 59),(R Z1345 u59 59)⟩,Z1890,Z2594⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2764,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z931,Z3689,Z931,Z931⟩,⟨Z1487,Z4131,Z1487,Z1487⟩,Z2156⟩,⟨⟨Z460,(R u57 Z2926 57),Z460,Z460⟩,⟨Z1057,Z3873,Z1057,Z1057⟩,(R u128 Z1629 128),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R Z601 u5 5),(R u128 Z3305 128),(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1216,(R Z3973 u60 60),Z1216,Z1216⟩,Z1778,(R u112 Z2476 112)⟩,⟨⟨Z777,Z3501,Z777,Z777⟩,⟨Z1370,(R Z4060 u60 60),Z1370,Z1370⟩,(R u6 Z1925 6),Z2632⟩⟩,⟨⟨⟨(R u71 Z309 71),Z2792,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z963,Z3735,Z963,Z963⟩,⟨Z1517,Z4156,Z1517,Z1517⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z493,(R u121 Z3040 121),Z493,Z493⟩,⟨(R u70 Z1097 70),Z3903,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1679 65),(R u112 Z2359 112)⟩,⟨⟨(R u6 Z635 6),Z3333,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u121 Z1258 121),Z3995,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R (R Z1823 u44 44) u52 52),Z2511⟩,⟨⟨(R u65 Z828 65),Z3563,(R u65 Z828 65),(R u65 Z828 65)⟩,⟨Z1407,(R Z4077 u32 32),Z1407,Z1407⟩,(R u7 Z1968 7),Z2681⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2707,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z876,Z3595,Z876,Z876⟩,⟨Z1428,(R (R Z4099 u32 32) u60 60),Z1428,Z1428⟩,Z2017⟩,⟨⟨(R u1 Z386 1),Z2823,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z998,Z3783,Z998,Z998⟩,Z1561,Z2258⟩,⟨⟨Z529,(R (R Z3209 u122 122) u125 125),Z529,Z529⟩,⟨(R u71 Z1144 71),(R Z3933 u60 60),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1722,Z2401⟩,⟨⟨(R u70 Z679 70),Z3403,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1309,Z4030,Z1309,Z1309⟩,Z1863,Z2570⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2750 u125 125),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z905,Z3652,Z905,Z905⟩,⟨Z1462,Z4118,Z1462,Z1462⟩,(R u57 Z2083 57)⟩,⟨⟨Z433,Z2863,Z433,Z433⟩,⟨Z1035,Z3830,Z1035,Z1035⟩,Z1581,Z2280⟩,⟨⟨Z574,(R u128 Z3292 128),Z574,Z574⟩,⟨Z1191,Z3956,Z1191,Z1191⟩,Z1749,(R u112 Z2463 112)⟩,⟨⟨(R u71 Z726 71),Z3441,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1350,Z4047,Z1350,Z1350⟩,(R Z1901 u69 69),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2768,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z939,Z3708,Z939,Z939⟩,⟨Z1499,(R Z4137 u60 60),Z1499,Z1499⟩,(R Z2165 u105 105)⟩,⟨⟨Z469,(R u121 Z2936 121),Z469,Z469⟩,⟨(R u6 Z1067 6),Z3877,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨Z609,(R u128 (R u112 Z3309 112) 128),Z609,Z609⟩,⟨(R u57 Z1226 57),Z3977,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1786,(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨Z786,Z3510,Z786,Z786⟩,⟨Z1374,(R Z4064 u32 32),Z1374,Z1374⟩,(R u70 Z1940 70),Z2642⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2801,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R Z976 u52 52),Z3746,(R Z976 u52 52),(R Z976 u52 52)⟩,⟨Z1522,Z4160,Z1522,Z1522⟩,Z2205⟩,⟨⟨Z501,(R u128 Z3084 128),Z501,Z501⟩,⟨(R u70 Z1103 70),Z3910,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1693,Z2363⟩,⟨⟨(R u6 Z644 6),Z3341,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1269,(R Z4010 u60 60),Z1269,Z1269⟩,Z1828,(R u121 Z2523 121)⟩,⟨⟨(R u65 Z835 65),Z3569,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1411,Z4081,Z1411,Z1411⟩,(R u7 Z1976 7),Z2685⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z2724 u61 61),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z884,Z3610,Z884,Z884⟩,⟨Z1434,Z4103,Z1434,Z1434⟩,(R u112 Z2039 112)⟩,⟨⟨(R u65 Z402 65),Z2841,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1002,Z3789,Z1002,Z1002⟩,Z1565,(R u112 Z2262 112)⟩,⟨⟨(R Z551 u44 44),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R u71 Z1152 71),Z3938,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1730,(R u112 Z2411 112)⟩,⟨⟨(R u7 Z694 7),Z3410,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨(R Z1319 u122 122),Z4034,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R Z1875 u5 5),Z2580⟩⟩,⟨⟨⟨Z141,Z2754,Z141,Z141⟩,⟨Z916,Z3658,Z916,Z916⟩,⟨Z1471,Z4122,Z1471,Z1471⟩,Z2126⟩,⟨⟨Z443,(R Z2883 u64 64),Z443,Z443⟩,⟨Z1043,Z3835,Z1043,Z1043⟩,Z1585,(R Z2297 u61 61)⟩,⟨⟨Z578,(R u128 Z3297 128),Z578,Z578⟩,⟨Z1198,Z3960,Z1198,Z1198⟩,Z1760,(R u128 (R u112 Z2467 112) 128)⟩,⟨⟨(R u71 Z732 71),Z3469,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1355,Z4051,Z1355,Z1355⟩,(R u6 Z1912 6),Z2623⟩⟩,⟨⟨⟨(R u7 Z293 7),Z2782,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z948,Z3715,Z948,Z948⟩,⟨Z1508,Z4148,Z1508,Z1508⟩,(R Z2169 u122 122)⟩,⟨⟨Z474,(R u121 Z3026 121),Z474,Z474⟩,⟨(R u6 Z1074 6),Z3881,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),Z2339⟩,⟨⟨Z616,Z3318,Z616,Z616⟩,⟨(R u57 Z1234 57),Z3983,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1796,(R u57 Z2493 57)⟩,⟨⟨(R u1 Z802 1),Z3519,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1383,Z4068,Z1383,Z1383⟩,(R u70 Z1949 70),Z2646⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z2806,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z981,Z3757,Z981,Z981⟩,⟨Z1531,Z4164,Z1531,Z1531⟩,(R Z2219 u105 105)⟩,⟨⟨Z507,Z3088,Z507,Z507⟩,⟨(R u7 Z1116 7),Z3915,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1698,(R u112 Z2368 112)⟩,⟨⟨(R u6 Z651 6),Z3373,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1280,Z4017,Z1280,Z1280⟩,Z1837,(R u121 Z2531 121)⟩,⟨⟨Z847,Z3575,Z847,Z847⟩,⟨Z1415,Z4086,Z1415,Z1415⟩,(R u71 Z1988 71),Z2689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2474790 ok2474790)
